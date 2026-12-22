# A page of a join in key order: a merge join stops at the LIMIT, but this engine reads its inner side whole before the
# first joined row, so the planner takes the nested loop. Without a LIMIT, or with one that wants nearly all, the merge
# join stays.

setup
{
 CREATE TABLE mg_r (fid int, ln int, n int, PRIMARY KEY (fid, ln));
 CREATE TABLE mg_p (fid int, ln int, cost float8, PRIMARY KEY (fid, ln));
 INSERT INTO mg_r SELECT i / 100, i % 100, i FROM generate_series(0, 99999) i;
 INSERT INTO mg_p SELECT i / 100, i % 100, i / 8.0 FROM generate_series(0, 99999) i;
}
setup		{ VACUUM ANALYZE mg_r; }
setup		{ VACUUM ANALYZE mg_p; }

teardown
{
 DROP TABLE mg_r, mg_p;
}

session s1
setup		{ BEGIN; SET LOCAL enable_hashjoin = off; SET LOCAL enable_sort = off; SET LOCAL max_parallel_workers_per_gather = 0; }
step page	{
 EXPLAIN (COSTS OFF) SELECT r.fid, r.ln, r.n, p.cost FROM mg_r r JOIN mg_p p ON p.fid = r.fid AND p.ln = r.ln
 WHERE (r.fid, r.ln) > (10, 0) ORDER BY r.fid, r.ln LIMIT 3000;
}
step rows	{
 SELECT count(*), min(n), max(n), sum(cost) FROM (SELECT r.n, p.cost FROM mg_r r JOIN mg_p p ON p.fid = r.fid AND p.ln = r.ln
 WHERE (r.fid, r.ln) > (10, 0) ORDER BY r.fid, r.ln LIMIT 3000) x;
}
step most	{
 EXPLAIN (COSTS OFF) SELECT r.fid, r.ln, r.n, p.cost FROM mg_r r JOIN mg_p p ON p.fid = r.fid AND p.ln = r.ln
 ORDER BY r.fid, r.ln LIMIT 99999;
}
step whole	{
 EXPLAIN (COSTS OFF) SELECT r.fid, r.ln, r.n, p.cost FROM mg_r r JOIN mg_p p ON p.fid = r.fid AND p.ln = r.ln
 ORDER BY r.fid, r.ln;
}
teardown	{ ROLLBACK; }

permutation page rows most whole
