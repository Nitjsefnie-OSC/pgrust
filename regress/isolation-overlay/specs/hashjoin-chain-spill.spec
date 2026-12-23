# A hash join whose rows go on into further joins (a chain in one pipeline) spills its build past the memory share: the
# rows of the spilled partitions pass the later joins, a hash join and a nested loop over an index, in a second pass. The
# large build is first, in the middle and last; under LIMIT, an aggregate, LEFT, SEMI and ANTI joins.

setup
{
 CREATE TABLE cs_p (fid int, ln int, cost float8, PRIMARY KEY (fid, ln));
 CREATE TABLE cs_r (fid int, ln int, did int, n int, pad text, PRIMARY KEY (fid, ln));
 CREATE TABLE cs_f (fid int PRIMARY KEY, v text);
 CREATE TABLE cs_d (id int PRIMARY KEY, v text);
 INSERT INTO cs_p SELECT i / 200, i % 200, i % 1000 / 8.0 FROM generate_series(0, 299999) i WHERE i % 7 <> 0;
 INSERT INTO cs_r SELECT i / 200, i % 200, i % 60, ((i::int8 * 7919) % 1000003)::int, 'pad' || i FROM generate_series(0, 299999) i;
 INSERT INTO cs_f SELECT i, 'f' || i FROM generate_series(0, 1499) i WHERE i % 5 <> 0;
 INSERT INTO cs_d SELECT i, 'd' || i FROM generate_series(0, 49) i;
}
setup		{ ANALYZE cs_p, cs_r, cs_f, cs_d; }

teardown
{
 DROP TABLE cs_p, cs_r, cs_f, cs_d;
}

session s1
setup		{ BEGIN; SET LOCAL enable_mergejoin = off; SET LOCAL work_mem = '1MB'; }
step serial	{ SET LOCAL max_parallel_workers_per_gather = 0; }
step top	{
 SELECT r.n, r.ln, f.v, d.v, p.cost, r.pad FROM cs_r r JOIN cs_p p ON p.fid = r.fid AND p.ln = r.ln JOIN cs_f f ON f.fid = r.fid JOIN cs_d d ON d.id = r.did
 ORDER BY r.n DESC, r.fid, r.ln LIMIT 5;
}
step agg	{
 SELECT count(*), sum(r.n), sum(p.cost), sum(length(f.v || d.v || r.pad))
 FROM cs_r r JOIN cs_p p ON p.fid = r.fid AND p.ln = r.ln JOIN cs_f f ON f.fid = r.fid JOIN cs_d d ON d.id = r.did;
}
step outer	{
 SELECT count(*), sum(r.n), count(p.cost), count(f.v), count(d.v), sum(length(coalesce(f.v, '-') || coalesce(d.v, '-') || r.pad))
 FROM cs_r r LEFT JOIN cs_p p ON p.fid = r.fid AND p.ln = r.ln LEFT JOIN cs_f f ON f.fid = r.fid LEFT JOIN cs_d d ON d.id = r.did;
}
step semi	{
 SELECT count(*), sum(r.n), count(d.v) FROM cs_r r LEFT JOIN cs_d d ON d.id = r.did
 WHERE EXISTS (SELECT 1 FROM cs_p p WHERE p.fid = r.fid AND p.ln = r.ln) AND NOT EXISTS (SELECT 1 FROM cs_f f WHERE f.fid = r.fid);
}
step grp	{
 SELECT f.v, count(*), sum(p.cost) FROM cs_r r JOIN cs_p p ON p.fid = r.fid AND p.ln = r.ln JOIN cs_f f ON f.fid = r.fid JOIN cs_d d ON d.id = r.did
 GROUP BY f.v ORDER BY 3 DESC, 1 LIMIT 5;
}
step nest	{
 SELECT count(*), sum(r.n), sum(length(f.v || g.v || r.pad))
 FROM cs_r r JOIN cs_p p ON p.fid = r.fid AND p.ln = r.ln
 JOIN LATERAL (SELECT v FROM cs_f WHERE fid = r.fid OFFSET 0) f ON true
 LEFT JOIN LATERAL (SELECT v FROM cs_f WHERE fid = r.did OFFSET 0) g ON true;
}
step explain	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT r.n, f.v, g.v FROM cs_r r JOIN cs_p p ON p.fid = r.fid AND p.ln = r.ln
 JOIN LATERAL (SELECT v FROM cs_f WHERE fid = r.fid OFFSET 0) f ON true
 LEFT JOIN LATERAL (SELECT v FROM cs_f WHERE fid = r.did OFFSET 0) g ON true ORDER BY r.n + p.ln DESC LIMIT 5;
}
teardown	{ ROLLBACK; }

permutation serial top agg outer semi grp nest explain
permutation top agg outer semi grp nest
