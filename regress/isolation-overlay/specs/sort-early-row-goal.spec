# The ten largest rows of a join: PostgreSQL sorts the driving table before the join only under a Gather Merge. This
# planner builds no Gather and offers that sort under a row goal, so the join stops after ten rows. Without a LIMIT the
# sort stays on top. ANALYZE reads every row: on a sample the order of the two lookups changes from run to run.

setup
{
 CREATE TABLE se_r (id int, fid int, ln int, n int, m int);
 CREATE TABLE se_p (fid int, ln int, cost float8, PRIMARY KEY (fid, ln));
 CREATE TABLE se_m (m int PRIMARY KEY, name text);
 INSERT INTO se_r SELECT i, i / 100, i % 100, (i * 7919) % 100003, i % 5 FROM generate_series(0, 19999) i;
 INSERT INTO se_p SELECT i / 100, i % 100, i / 8.0 FROM generate_series(0, 199999) i;
 INSERT INTO se_m SELECT i, 'm' || i FROM generate_series(0, 3) i;
}
setup		{ SET default_statistics_target = 1000; }
setup		{ VACUUM ANALYZE se_r; }
setup		{ VACUUM ANALYZE se_p; }
setup		{ VACUUM ANALYZE se_m; }

teardown
{
 DROP TABLE se_r, se_p, se_m;
}

session s1
setup		{ BEGIN; SET LOCAL max_parallel_workers_per_gather = 0; }
step plan	{
 EXPLAIN (COSTS OFF) SELECT r.id, r.n, p.cost, m.name FROM se_r r JOIN se_p p ON p.fid = r.fid AND p.ln = r.ln
 LEFT JOIN se_m m ON m.m = r.m ORDER BY r.n DESC LIMIT 10;
}
step top	{
 SELECT r.id, r.n, p.cost, m.name FROM se_r r JOIN se_p p ON p.fid = r.fid AND p.ln = r.ln
 LEFT JOIN se_m m ON m.m = r.m ORDER BY r.n DESC LIMIT 10;
}
step inner	{
 SELECT r.id, r.n, p.cost, m.name FROM se_r r JOIN se_p p ON p.fid = r.fid AND p.ln = r.ln
 JOIN se_m m ON m.m = r.m WHERE r.n > 50 ORDER BY r.n, r.id LIMIT 7 OFFSET 3;
}
step whole	{
 EXPLAIN (COSTS OFF) SELECT r.id, r.n, p.cost, m.name FROM se_r r JOIN se_p p ON p.fid = r.fid AND p.ln = r.ln
 LEFT JOIN se_m m ON m.m = r.m ORDER BY r.n DESC;
}
teardown	{ ROLLBACK; }

permutation plan top inner whole
