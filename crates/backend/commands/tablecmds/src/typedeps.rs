// find_composite_type_dependencies and its subroutines (tablecmds.c, 18.7): the uses of a type
// that forbid altering it.
use std::collections::HashSet;

use cache_syscache::cacheinfo::{CONSTROID, INDEXRELID, PARTRELID, PROCOID, RELOID, TYPEOID};
use cache_syscache::{CatCTuple, SysCacheKey};
use datum::Datum;
use mcx::Mcx;
use pg_depend::ObjectAddress;
use types_core::{
    InvalidOid, Oid, CONSTRAINT_RELATION_ID, PROCEDURE_RELATION_ID, RELATION_RELATION_ID,
    TYPE_RELATION_ID,
};
use types_error::{PgError, PgResult, ERRCODE_FEATURE_NOT_SUPPORTED};
use types_nodes::{Node, NodeList};
use types_rel::{AccessExclusiveLock, AccessShareLock, Relation};

use crate::alter::oid_scankey;

const CastRelationId: Oid = 2605;
const IndexRelationId: Oid = 2610;
const OperatorRelationId: Oid = 2617;
const PartitionedRelationId: Oid = 3350;
const StatisticExtRelationId: Oid = 3381;

const Anum_pg_class_reloftype: i32 = 5;
const Anum_pg_proc_proargdefaults: i32 = 24;
const Anum_pg_proc_prosqlbody: i32 = 28;
const Anum_pg_type_typdefaultbin: i32 = 30;
const Anum_pg_index_indexrelid: i32 = 1;
const Anum_pg_index_indexprs: i32 = 20;
const Anum_pg_index_indpred: i32 = 21;
const Anum_pg_partitioned_table_partrelid: i32 = 1;
const Anum_pg_partitioned_table_partexprs: i32 = 8;
const Anum_pg_statistic_ext_oid: i32 = 1;
const Anum_pg_statistic_ext_stxexprs: i32 = 9;

// C's (origRelation, origTypeName): what the error messages say is altered.
enum Altered {
    Type(String),
    ForeignTable(String),
    Table(String),
}

impl Altered {
    // `user`: the column or object that uses it.
    fn used_by(&self, user: &str) -> Box<PgError> {
        let msg = match self {
            Altered::Type(name) => format!("cannot alter type \"{name}\" because {user} uses it"),
            Altered::ForeignTable(name) => {
                format!("cannot alter foreign table \"{name}\" because {user} uses its row type")
            }
            Altered::Table(name) => {
                format!("cannot alter table \"{name}\" because {user} uses its row type")
            }
        };
        Box::new(PgError::error(msg).with_sqlstate(ERRCODE_FEATURE_NOT_SUPPORTED))
    }

    // report_type_used_in_expr
    fn used_in_expr(&self, mcx: Mcx<'_>, obj: &ObjectAddress) -> Box<PgError> {
        match catalog_dependency::getObjectDescription(mcx, obj) {
            Ok(desc) => self.used_by(&desc.unwrap_or_default()),
            Err(e) => e,
        }
    }
}

pub fn find_composite_type_dependencies(
    mcx: Mcx<'_>,
    type_oid: Oid,
    orig_type_name: &str,
) -> PgResult<()> {
    find(mcx, type_oid, &Altered::Type(orig_type_name.to_string()))
}

pub(crate) fn find_composite_type_dependencies_rel(
    mcx: Mcx<'_>,
    type_oid: Oid,
    orig_rel: &Relation<'_>,
) -> PgResult<()> {
    let name = orig_rel.name().to_string();
    let altered = match orig_rel.rd_rel.relkind {
        types_rel::RELKIND_COMPOSITE_TYPE => Altered::Type(name),
        types_rel::RELKIND_FOREIGN_TABLE => Altered::ForeignTable(name),
        _ => Altered::Table(name),
    };
    find(mcx, type_oid, &altered)
}

fn find(mcx: Mcx<'_>, type_oid: Oid, altered: &Altered) -> PgResult<()> {
    let mut visited = HashSet::new();
    find_recurse(mcx, type_oid, altered, &mut visited)?;
    find_missing(mcx, altered, &visited)
}

// find_composite_type_dependencies_recurse
fn find_recurse(
    mcx: Mcx<'_>,
    type_oid: Oid,
    altered: &Altered,
    visited: &mut HashSet<Oid>,
) -> PgResult<()> {
    stack_depth::check_stack_depth()?;
    if !visited.insert(type_oid) {
        return Ok(());
    }
    // a concurrent command adding a dependency to the type is seen, or waits
    lmgr::LockDatabaseObject(TYPE_RELATION_ID, type_oid, 0, AccessExclusiveLock)?;

    let dep_rel = table::table_open(mcx, pg_depend::DependRelationId, AccessShareLock)?;
    const Anum_pg_depend_classid: i32 = 1;
    const Anum_pg_depend_objid: i32 = 2;
    const Anum_pg_depend_objsubid: i32 = 3;
    const Anum_pg_depend_refclassid: usize = 4;
    const Anum_pg_depend_refobjid: usize = 5;
    let keys = [
        oid_scankey(Anum_pg_depend_refclassid, TYPE_RELATION_ID),
        oid_scankey(Anum_pg_depend_refobjid, type_oid),
    ];
    let mut scan = genam::systable_beginscan(
        mcx,
        &dep_rel,
        pg_depend::DependReferenceIndexId,
        true,
        None,
        &keys,
    )?;
    while let Some(tup) = genam::systable_getnext(mcx, &mut scan)? {
        let get = |anum: i32| {
            let mut isnull = false;
            // SAFETY: fixed NOT NULL pg_depend columns under its descriptor.
            unsafe { types_tuple::heap_getattr(tup, anum, dep_rel.descr(), &mut isnull) }
        };
        let depobj = ObjectAddress::sub_set(
            get(Anum_pg_depend_classid).as_oid(),
            get(Anum_pg_depend_objid).as_oid(),
            get(Anum_pg_depend_objsubid).as_i32(),
        );
        check_dependency(mcx, &depobj, type_oid, altered, visited)?;
    }
    genam::systable_endscan(mcx, scan)?;
    dep_rel.close(AccessShareLock)
}

// check_composite_type_dependency: a dependency on a type prevents altering it, but for the cases known to be safe.
fn check_dependency(
    mcx: Mcx<'_>,
    depobj: &ObjectAddress,
    type_oid: Oid,
    altered: &Altered,
    visited: &mut HashSet<Oid>,
) -> PgResult<()> {
    let objid = depobj.objectId;
    match depobj.classId {
        // the function behind an operator or a cast has a dependency of its own
        OperatorRelationId | CastRelationId => Ok(()),
        PROCEDURE_RELATION_ID => {
            // an argument or result of the type is fine, a DEFAULT or an SQL body that holds one is not; the lock keeps
            // CREATE OR REPLACE FUNCTION from adding a DEFAULT meanwhile
            lmgr::LockDatabaseObject(PROCEDURE_RELATION_ID, objid, 0, AccessShareLock)?;
            let tup = lookup(PROCOID, objid, "function")?;
            for attnum in [Anum_pg_proc_proargdefaults, Anum_pg_proc_prosqlbody] {
                check_expr(mcx, PROCOID, &tup, attnum, type_oid, altered, depobj)?;
            }
            cache_syscache::ReleaseSysCache(tup);
            Ok(())
        }
        CONSTRAINT_RELATION_ID => {
            let tup = lookup(CONSTROID, objid, "constraint")?;
            let contypid = pg_constraint::Anum_pg_constraint_contypid as i32;
            let (contypid, _) = cache_syscache::SysCacheGetAttr(CONSTROID, &tup, contypid)?;
            // a domain's own CHECK depends on the domain; only its expression can hold a value of the type
            if contypid.as_oid() != type_oid {
                return Err(altered.used_in_expr(mcx, depobj));
            }
            lmgr::LockDatabaseObject(CONSTRAINT_RELATION_ID, objid, 0, AccessShareLock)?;
            let conbin = pg_constraint::Anum_pg_constraint_conbin as i32;
            check_expr(mcx, CONSTROID, &tup, conbin, type_oid, altered, depobj)?;
            cache_syscache::ReleaseSysCache(tup);
            Ok(())
        }
        TYPE_RELATION_ID => {
            // an array, domain or range over the type: its uses count, and a domain's DEFAULT can hold a value
            find_recurse(mcx, objid, altered, visited)?;
            let tup = lookup(TYPEOID, objid, "type")?;
            check_expr(mcx, TYPEOID, &tup, Anum_pg_type_typdefaultbin, type_oid, altered, depobj)?;
            cache_syscache::ReleaseSysCache(tup);
            Ok(())
        }
        RELATION_RELATION_ID => {
            let rel = relation_seams::relation_open::call(mcx, objid, AccessShareLock)?;
            check_relation(mcx, &rel, depobj, type_oid, altered, visited)?;
            rel.close(AccessShareLock)
        }
        // a rule, column default, trigger, policy, statistics object, publication: its expression holds the type
        _ => Err(altered.used_in_expr(mcx, depobj)),
    }
}

fn check_relation<'mcx>(
    mcx: Mcx<'mcx>,
    rel: &Relation<'mcx>,
    depobj: &ObjectAddress,
    type_oid: Oid,
    altered: &Altered,
    visited: &mut HashSet<Oid>,
) -> PgResult<()> {
    let relkind = rel.rd_rel.relkind;
    let natts = rel.rd_att.natts as usize;
    let sub = depobj.objectSubId;
    // a whole-relation dependency counts for the relation's column of the type: an index expression's result
    // type had no dependency of its own before 18.7
    let att = if sub > 0 && sub as usize <= natts {
        Some(rel.rd_att.attr(sub as usize - 1))
    } else {
        (0..natts).map(|i| rel.rd_att.attr(i)).find(|a| a.atttypid == type_oid && !a.attisdropped)
    };
    if let Some(att) = att {
        // a foreign table stores no rows but can have statistics
        if types_rel::RELKIND_HAS_STORAGE(relkind)
            || types_rel::RELKIND_HAS_PARTITIONS(relkind)
            || relkind == types_rel::RELKIND_FOREIGN_TABLE
        {
            let attname = String::from_utf8_lossy(att.attname.name_str());
            return Err(altered.used_by(&format!("column \"{}.{attname}\"", rel.name())));
        }
        // a view or composite type is no problem itself, its rowtype's uses can be
        if rel.rd_rel.reltype != InvalidOid && rel.rd_rel.reltype != type_oid {
            find_recurse(mcx, rel.rd_rel.reltype, altered, visited)?;
        }
    }
    if sub != 0 {
        return Ok(());
    }

    // The type as a whole: the expressions are read from the catalog, as the relcache's are constant-folded.
    let used_in = |expr: Node<'mcx>| -> PgResult<bool> {
        pg_depend::CheckTypeDependencyInSingleRelExpr(mcx, expr, rel.rd_id, type_oid)
    };
    if relkind == types_rel::RELKIND_PARTITIONED_TABLE {
        let tup = lookup(PARTRELID, rel.rd_id, "partition key of relation")?;
        let (d, isnull) =
            cache_syscache::SysCacheGetAttr(PARTRELID, &tup, Anum_pg_partitioned_table_partexprs)?;
        if let Some(exprs) = node_tree(mcx, d, isnull)? {
            for expr in list_of(&exprs) {
                // the partitions' bounds hold values of the result type
                if nodes_core::expr_type(expr) == type_oid || used_in(expr)? {
                    return Err(altered.used_in_expr(mcx, depobj));
                }
            }
        }
        cache_syscache::ReleaseSysCache(tup);
    }
    if relkind == types_rel::RELKIND_INDEX || relkind == types_rel::RELKIND_PARTITIONED_INDEX {
        let tup = lookup(INDEXRELID, rel.rd_id, "index")?;
        for attnum in [Anum_pg_index_indexprs, Anum_pg_index_indpred] {
            let (d, isnull) = cache_syscache::SysCacheGetAttr(INDEXRELID, &tup, attnum)?;
            if let Some(expr) = node_tree(mcx, d, isnull)? {
                if used_in(expr)? {
                    return Err(altered.used_in_expr(mcx, depobj));
                }
            }
        }
        cache_syscache::ReleaseSysCache(tup);
    }
    // its own rowtype, and a typed table (find_typed_table_dependencies'), are fine; any other reason is not known
    if rel.rd_rel.reltype == type_oid {
        return Ok(());
    }
    let tup = lookup(RELOID, rel.rd_id, "relation")?;
    let (reloftype, _) = cache_syscache::SysCacheGetAttr(RELOID, &tup, Anum_pg_class_reloftype)?;
    if reloftype.as_oid() != type_oid {
        return Err(altered.used_in_expr(mcx, depobj));
    }
    cache_syscache::ReleaseSysCache(tup);
    Ok(())
}

// find_missing_composite_type_dependencies: before 18.7 the result type of a PARTITION BY, index or
// statistics expression had no pg_depend entry; a cluster made earlier still lacks them.
fn find_missing(mcx: Mcx<'_>, altered: &Altered, types: &HashSet<Oid>) -> PgResult<()> {
    for (catalog, oid_attnum, exprs_attnum, class) in [
        (
            PartitionedRelationId,
            Anum_pg_partitioned_table_partrelid,
            Anum_pg_partitioned_table_partexprs,
            RELATION_RELATION_ID,
        ),
        (IndexRelationId, Anum_pg_index_indexrelid, Anum_pg_index_indexprs, RELATION_RELATION_ID),
        (
            StatisticExtRelationId,
            Anum_pg_statistic_ext_oid,
            Anum_pg_statistic_ext_stxexprs,
            StatisticExtRelationId,
        ),
    ] {
        let rel = table::table_open(mcx, catalog, AccessShareLock)?;
        let mut scan = genam::systable_beginscan(mcx, &rel, InvalidOid, false, None, &[])?;
        while let Some(tup) = genam::systable_getnext(mcx, &mut scan)? {
            let get = |anum: i32| {
                let mut isnull = false;
                // SAFETY: a column of this catalog under its own descriptor.
                let d = unsafe { types_tuple::heap_getattr(tup, anum, rel.descr(), &mut isnull) };
                (d, isnull)
            };
            let (d, isnull) = get(exprs_attnum);
            let Some(exprs) = node_tree(mcx, d, isnull)? else { continue };
            if list_of(&exprs).any(|e| types.contains(&nodes_core::expr_type(e))) {
                let obj = ObjectAddress::set(class, get(oid_attnum).0.as_oid());
                return Err(altered.used_in_expr(mcx, &obj));
            }
        }
        genam::systable_endscan(mcx, scan)?;
        rel.close(AccessShareLock)?;
    }
    Ok(())
}

fn lookup(cache_id: i32, oid: Oid, what: &str) -> PgResult<CatCTuple> {
    cache_syscache::SearchSysCache1(cache_id, SysCacheKey::Value(Datum::from_oid(oid)))?.ok_or_else(
        || Box::new(PgError::error(format!("cache lookup failed for {what} {oid}"))),
    )
}

// The pg_node_tree column `attnum` of `tup`, refused when it depends on the type.
fn check_expr(
    mcx: Mcx<'_>,
    cache_id: i32,
    tup: &CatCTuple,
    attnum: i32,
    type_oid: Oid,
    altered: &Altered,
    depobj: &ObjectAddress,
) -> PgResult<()> {
    let (d, isnull) = cache_syscache::SysCacheGetAttr(cache_id, tup, attnum)?;
    if let Some(expr) = node_tree(mcx, d, isnull)? {
        if catalog_dependency::CheckTypeDependencyInExpr(expr, &NodeList::nil(), type_oid)? {
            return Err(altered.used_in_expr(mcx, depobj));
        }
    }
    Ok(())
}

fn node_tree<'mcx>(mcx: Mcx<'mcx>, d: Datum, isnull: bool) -> PgResult<Option<Node<'mcx>>> {
    if isnull {
        return Ok(None);
    }
    let p = d.as_usize() as *const u8;
    // SAFETY: a non-null pg_node_tree datum is a live varlena through its extent.
    let image = unsafe { core::slice::from_raw_parts(p, types_tuple::varatt::varsize_any(p)) };
    let payload = varlena::open_image(mcx, image)?;
    let text = core::str::from_utf8(payload.as_bytes()).expect("a node tree is UTF-8");
    readfuncs::stringToNode(mcx, text).map(Some)
}

fn list_of<'a, 'mcx>(exprs: &'a Node<'mcx>) -> impl Iterator<Item = Node<'mcx>> + 'a {
    exprs.as_list().expect("a stored expression list").iter()
}
