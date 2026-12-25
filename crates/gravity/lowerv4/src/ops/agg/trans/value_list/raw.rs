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

    /// percentile_cont at the fraction of bits `p` over the list of words `tail` and `n`, its bits into `out` (left as it
    /// is when the list is empty). 1, or 0 with the error stashed.
    /// # Safety: the list's nodes live, the caller's alone, `out` a word.
    pub(crate) unsafe fn list_cont(tail: u64, n: u64, p: u64, out: u64) -> u64 {
        match gravity_fn::value_list::percentile_cont(&NumDyn { lo: 0, hi: 0, tail, n }, f64::from_bits(p)) {
            Ok(v) => {
                if let Some(v) = v {
                    (out as *mut u64).write(v.to_bits());
                }
                1
            }
            Err(e) => (gravity_fn::stash_error(e), 0).1,
        }
    }
}
