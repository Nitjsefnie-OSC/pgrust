# A lookup by a primary key of two columns, once for each row that key names: no key comes twice, so a cache of the
# lookups never hits. The planner counts every key and leaves the Memoize out. A key that repeats still gets one.

setup
{
 CREATE TABLE uk_r (a int, b int, n int, PRIMARY KEY (a, b));
 CREATE TABLE uk_p (a int, b int, y int, PRIMARY KEY (a, b));
 INSERT INTO uk_r SELECT i / 300, i % 300, i % 50 FROM generate_series(0, 59999) i;
 INSERT INTO uk_p SELECT i / 300, i % 300, i FROM generate_series(0, 59999) i;
}
setup		{ VACUUM ANALYZE uk_r; }
setup		{ VACUUM ANALYZE uk_p; }

teardown
{
 DROP TABLE uk_r, uk_p;
}

session s1
setup		{ BEGIN; SET LOCAL enable_hashjoin = off; SET LOCAL enable_mergejoin = off; SET LOCAL max_parallel_workers_per_gather = 0; }
step unique	{ EXPLAIN (COSTS OFF) SELECT count(*), sum(p.y) FROM uk_r r LEFT JOIN uk_p p ON p.a = r.a AND p.b = r.b; }
step rows	{ SELECT count(*), sum(p.y) FROM uk_r r LEFT JOIN uk_p p ON p.a = r.a AND p.b = r.b; }
step repeats	{ EXPLAIN (COSTS OFF) SELECT count(*), sum(p.y) FROM uk_r r LEFT JOIN uk_p p ON p.a = r.n AND p.b = r.n; }
teardown	{ ROLLBACK; }

permutation unique rows repeats
