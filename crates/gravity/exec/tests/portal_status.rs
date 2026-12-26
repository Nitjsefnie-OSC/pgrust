//! A served portal is ACTIVE while its Execute runs, as PostgreSQL's PortalRun marks it: PortalDrop refuses it then, so a
//! function of the statement cannot close the portal it runs in. Its own binary: it sets seams.

use std::cell::{Cell, RefCell};

use types_portal::{PortalCleanupHook, PortalStatus, PORTAL_ACTIVE, PORTAL_DEFINED, PORTAL_FAILED, PORTAL_READY};
use types_resowner::ResourceOwner;

thread_local! {
    static OWNER: Cell<ResourceOwner> = const { Cell::new(ResourceOwner::NULL) };
    static SEEN: RefCell<Vec<Option<PortalStatus>>> = const { RefCell::new(Vec::new()) };
}

#[test]
fn a_served_portal_is_active_while_it_runs() {
    xact_seams::get_current_sub_transaction_id::set(|| 1);
    xact_seams::get_current_transaction_nest_level::set(|| 1);
    xact_portal_seams::get_current_statement_start_timestamp::set(|| 0);
    resowner_portal_seams::resource_owner_create_portal::set(|| ResourceOwner::from_parts(7, 1));
    resowner_seams::current_resource_owner::set(|| OWNER.get());
    // the run is between the two calls: the portal's owner taken, then given back
    resowner_seams::set_current_resource_owner::set(|o| {
        SEEN.with(|s| s.borrow_mut().push(portalmem::GetPortalByName(Some("p")).map(|p| p.borrow().status)));
        OWNER.set(o);
    });
    portalmem::EnablePortalManager();
    let portal = portalmem::CreatePortal("p", false, false).unwrap();
    let mut dest = tcop_dest::DestReceiver::DoNothing;
    let mut run = |status, gravity| {
        let mut p = portal.borrow_mut();
        (p.cleanup, p.status, p.gravity) = (PortalCleanupHook::None, status, gravity);
        drop(p);
        let r = gravity_exec::runner::execute(&portal, 0, &mut dest);
        let after = portal.borrow().status;
        (r.map(|r| r.is_none()).map_err(|e| e.message().to_string()), after, SEEN.take())
    };
    let active = vec![Some(PORTAL_ACTIVE); 2];
    // no point portal holds this token: the Execute fails
    let (r, after, seen) = run(PORTAL_READY, 1 << 63);
    assert!(r.unwrap_err().contains("whose state is gone"));
    assert_eq!((after, seen), (PORTAL_FAILED, active));
    // a portal not set up, or running already, is refused before anything runs
    for status in [PORTAL_DEFINED, PORTAL_ACTIVE] {
        assert_eq!(run(status, 1 << 63), (Err("portal \"p\" cannot be run".to_string()), status, vec![]));
    }
    // not a served portal: its own strategy's
    assert_eq!(run(PORTAL_READY, 0), (Ok(true), PORTAL_READY, vec![]));
}
