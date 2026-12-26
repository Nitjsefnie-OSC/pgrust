//! value_list.rs's entries: a value appended to a record's list, and percentile_cont's final over one.
#![allow(unsafe_code)]
use gravity_abi::breaker::NumDyn;
use gravity_abi::Ctx;

gravity_kernels::contract::host! {
    /// The float8 of bits `v` appended to the list at `slot` (an `AvgNumDyn` slot's four words), its nodes from the end's
    /// image cursor `images` (null: a pinned region each). 1, or 0 with the refusal noted.
    /// # Safety: `slot` a state its caller alone holds, `images` null or an end's cursor.
    pub(crate) unsafe fn list_row(ctx: u64, slot: u64, images: u64, v: u64) -> u64 {
        gravity_fn::value_list::push(&mut *(slot as *mut NumDyn), v, |need| {
            let d = crate::ops::agg::trans::code_copy::image_alloc(ctx as *mut Ctx, images as *mut u64, need);
            if d.is_null() {
                gravity_kernels::host_abi::pin_refused(need);
            }
            d
        }) as u64
    }

    /// percentile_cont at the fraction of bits `p` over the list of words `tail` and `n`, its bits left in the first word of
    /// the call's own slot `own` (not of an empty list), where an earlier final (`held`: the slot's words are its own) has
    /// left it already. 1, or 0 with the error stashed.
    /// # Safety: the list's nodes live, the caller's alone, `own` an `AvgNumDyn` slot of the caller's record.
    pub(crate) unsafe fn list_cont(tail: u64, n: u64, p: u64, own: u64, held: u64) -> u64 {
        let own = &mut *(own as *mut NumDyn);
        // names the fraction and the count: a list's own sum words are 0, which no fraction in range gives, nor a special's
        let kept = !p ^ n;
        if held != 0 && own.hi == kept {
            return 1;
        }
        match gravity_fn::value_list::percentile_cont(&NumDyn { lo: 0, hi: 0, tail, n }, f64::from_bits(p)) {
            Ok(v) => {
                if let Some(v) = v {
                    *own = NumDyn { lo: v.to_bits(), hi: kept, tail, n };
                }
                1
            }
            Err(e) => (gravity_fn::stash_error(e), 0).1,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A final leaves its answer in its slot and reads it again for the same fraction and count, not for others, nor where
    /// the slot's words are not its own.
    #[test]
    fn an_answer_is_kept_for_its_fraction_and_count() {
        let mut list = NumDyn::default();
        let node = |need: usize| vec![0u64; need.div_ceil(8)].leak().as_mut_ptr().cast::<u8>(); // alloc: Cold
        let add = |list: &mut NumDyn, v: f64| assert!(unsafe { gravity_fn::value_list::push(list, v.to_bits(), node) });
        let at = |list: &NumDyn, own: &mut NumDyn, p: f64, held: bool| {
            assert_eq!(unsafe { list_cont(list.tail, list.n, p.to_bits(), own as *mut NumDyn as u64, held as u64) }, 1);
            f64::from_bits(own.lo)
        };
        [3.0, 1.0, 2.0].iter().for_each(|&v| add(&mut list, v));
        let mut own = NumDyn { lo: 7, hi: !0.5f64.to_bits() ^ 3, tail: 0, n: 3 };
        assert_eq!(at(&list, &mut own, 0.5, false), 2.0, "words that are none");
        own.lo = 9.0f64.to_bits();
        assert_eq!(at(&list, &mut own, 0.5, true), 9.0, "kept");
        assert_eq!(at(&list, &mut own, 1.0, true), 3.0, "another fraction");
        add(&mut list, 8.0);
        assert_eq!(at(&list, &mut own, 1.0, true), 8.0, "one value more");
        // the list's own slot, where its sum words are 0
        let mut own = list;
        assert_eq!(at(&list, &mut own, 0.0, true), 1.0);
        assert_eq!((own.tail, own.n), (list.tail, list.n));
    }
}
