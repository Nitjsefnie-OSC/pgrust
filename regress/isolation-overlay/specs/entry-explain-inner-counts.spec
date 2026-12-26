# EXPLAIN ANALYZE of statements whose nodes run more than once or not at all: an inner bitmap scan, SubPlans (one with
# a LIMIT that runs again), an inner over an aggregate, a CTE's write without RETURNING, a merge join and an empty
# hash build; filters above a window, a LIMIT and one that runs again. Every node prints its rows and loops,
# PostgreSQL's where both engines read the node alike.

setup
{
 CREATE TABLE ic_a (id int PRIMARY KEY, m int, k int);
 CREATE TABLE ic_r (id int PRIMARY KEY, m int, f int);
 CREATE TABLE ic_d (id int PRIMARY KEY, v text);
 CREATE TABLE ic_n (id int PRIMARY KEY, m int);
 INSERT INTO ic_a SELECT g, g % 5, g % 7 FROM generate_series(1, 100) g;
 INSERT INTO ic_r SELECT g, g % 7, g % 10 FROM generate_series(1, 2000) g;
 INSERT INTO ic_d SELECT g, 'v' || g FROM generate_series(0, 10) g;
 CREATE INDEX ic_r_f ON ic_r (f);
 ANALYZE ic_a, ic_r, ic_d, ic_n;
}

teardown
{
 DROP TABLE ic_a, ic_r, ic_d, ic_n;
}

session s1
setup		{ BEGIN; SET LOCAL max_parallel_workers_per_gather = 0; }
step bitmap	{
 SET LOCAL enable_seqscan = off; SET LOCAL enable_indexscan = off; SET LOCAL enable_hashjoin = off; SET LOCAL enable_mergejoin = off;
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT a.id, r.id FROM ic_a a JOIN ic_r r ON r.f = a.m WHERE a.id <= 6;
}
step lateral	{
 SET LOCAL enable_hashjoin = off; SET LOCAL enable_mergejoin = off;
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT d.id, l.c FROM ic_d d LEFT JOIN LATERAL (SELECT count(*) c FROM ic_r r WHERE r.f = d.id AND r.id < 200) l ON true;
}
step merge	{
 SET LOCAL enable_hashjoin = off; SET LOCAL enable_nestloop = off;
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT * FROM ic_a a JOIN ic_d d ON d.id = a.m;
}
step lookup	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT a.id, (SELECT v FROM ic_d d WHERE d.id = a.m) FROM ic_a a;
}
step least	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT a.id, (SELECT min(r.id) FROM ic_r r WHERE r.f = a.m) FROM ic_a a WHERE a.id <= 7;
}
step result	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT a.id, (SELECT a.m + 1 WHERE a.id > 3) FROM ic_a a WHERE id < 9;
}
step arr	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 UPDATE ic_d SET v = (SELECT array(SELECT DISTINCT x FROM unnest(ARRAY[ic_d.v, 'a', 'b']) x ORDER BY x))[1] WHERE id < 4;
}
step empty	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 WITH s AS MATERIALIZED (SELECT * FROM ic_a), b AS MATERIALIZED (SELECT m, count(*) c FROM s WHERE id < 0 GROUP BY m)
 SELECT * FROM s JOIN b ON b.m = s.m;
}
step silent	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 WITH u AS (UPDATE ic_a SET k = k + 1 WHERE id < 5) SELECT count(*) FROM ic_d;
}
step removed	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT * FROM (SELECT f, id, max(id) OVER (PARTITION BY f) AS top FROM ic_r) z WHERE top - id < 100;
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT * FROM (SELECT f, id FROM ic_r ORDER BY m, id LIMIT 500) z WHERE f = 3;
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT d.id, z.id FROM ic_d d, LATERAL (SELECT r.id, r.m FROM ic_r r WHERE r.f = d.id ORDER BY r.id LIMIT 5) z WHERE z.m = 1;
}
teardown	{ ROLLBACK; }

permutation bitmap
permutation lateral
permutation merge
permutation lookup least result arr empty silent
permutation removed
