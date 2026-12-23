# regress/isolation-overlay

Merged onto the vendored PostgreSQL isolation tree
(`crates/postgres-18.6-reference/src/test/isolation`) to make the shadow
schedule. Copy `specs/*.spec` and `expected/*.out` in and append
`schedule.extra` to `isolation_schedule`. An `expected/*.out` here
REPLACES the vendor file of the same name. The vendor tree stays verbatim
upstream.

## Accepted divergences (expected output replaced)

- `expected/deadlock-parallel.out` (D575, Michael 2026-09-25: accept the
  divergence). Gravity's planner never builds a Gather or launches a
  PostgreSQL parallel worker (docs/gravity/milestone-1b.md §1.1 decision 6).
  So `debug_parallel_query = on` gets no single-copy Gather, and
  `e1l`/`e2l` take their xact-level advisory locks in the leader. The
  locks are then held until `e1c`/`e2c` rather than released when a
  worker exits, so `d2a1` completes after `e1c`. This is byte-identical
  to C PostgreSQL 18.6 running the spec with
  `max_parallel_workers_per_gather = 0` (its planner also disables
  parallel mode then).
- `expected/modifytable-lazy-recheck.out` (LAZY-RECHECK, lowerv4
  `ops/modifytable/lazy.rs`). A new spec, so nothing is replaced, but its
  last permutation is not C PostgreSQL 18's output. An UPDATE or DELETE
  whose plan shape has no served EvalPlanQual recheck runs with no
  recheck. When it meets a row another transaction changed, where
  PostgreSQL rechecks the row and writes it, the statement fails with
  SQLSTATE 40001 and writes nothing. The other permutations are
  byte-identical to PostgreSQL 18.7.
- `expected/entry-explain-inner-counts.out`. A new spec, so nothing is
  replaced, but three lines of its EXPLAIN ANALYZE are this engine's own
  counts, not C PostgreSQL 18's. A merge join's inner Sort is read to its
  end (11 rows for 5), the outer side of a join over an empty build is
  not read (0 rows for 1), and a Memoize over a bitmap scan prints no
  `Hits` line.
- `expected/hashjoin-chain-spill.out`. A new spec, so nothing is replaced,
  but the two Memoize nodes of its EXPLAIN ANALYZE are this engine's own
  counts, not C PostgreSQL 18's. The rows of a spilled build pass the later
  joins in a second pass with a fresh cache, so each Memoize misses every
  key once more (3000 for 1500 and 120 for 60) and the index scan under it
  runs that often. A Memoize prints `Memory Usage: 0kB`.
- `expected/mergejoin-row-goal.out`. A new spec, so nothing is replaced,
  but the plan of its first step is not C PostgreSQL 18's. A merge join
  reads its inner side whole before the first joined row, so under a LIMIT
  the planner charges that read up front and takes a nested loop where
  PostgreSQL takes the merge join. The rows are PostgreSQL's.
- `expected/sort-early-row-goal.out`. A new spec, so nothing is replaced,
  but the plan of its first step is not C PostgreSQL 18's. PostgreSQL sorts
  a relation in the query's order below a join only under a Gather Merge.
  This planner builds no Gather and offers that sort under a LIMIT, so the
  join stops after ten rows. The rows are PostgreSQL's.
- `expected/memoize-unique-key.out`. A new spec, so nothing is replaced,
  but the plan of its first step is not C PostgreSQL 18's. PostgreSQL
  estimates several columns of one table at no more than a tenth of its
  rows, even a whole primary key, and puts a Memoize that never hits over
  the lookup. This planner counts every row of the key and leaves the
  Memoize out. The rows are PostgreSQL's.
- `expected/window-byte-partition.out`. A new spec, so nothing is replaced,
  but the plans of its first and last pairs of steps are not C PostgreSQL
  18's. PostgreSQL sorts the input of a window by the locale's rules even
  where the sort only brings equal keys together. This planner sorts by
  bytes there. The rows are PostgreSQL's. It needs a server with ICU and
  the locale `en_US.utf8`.
