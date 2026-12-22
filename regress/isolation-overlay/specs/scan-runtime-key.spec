# Index keys evaluated at run time (stable expressions no constant folds). A bitmap or index scan re-opened per outer row
# reads the rows its key allows, not the whole table, whether the outer is a join's, a SubPlan's or a LATERAL's; an ordered
# index scan long enough for a parallel walk runs. A key that raises does so only when the scan is opened.

setup
{
 CREATE TABLE rk_o (id int, v text);
 INSERT INTO rk_o SELECT g, 'm' || g FROM generate_series(1, 50) g;
 CREATE TABLE rk_i (id int, h timestamptz, x int);
 INSERT INTO rk_i SELECT 1 + g % 50, '2026-01-01 00:00+00'::timestamptz + g * interval '1 hour', g FROM generate_series(1, 20000) g;
 CREATE INDEX rk_i_h ON rk_i (h);
 CREATE INDEX rk_i_x ON rk_i (x);
 CREATE TABLE rk_w AS SELECT '2026-01-01 00:00+00'::timestamptz + g * interval '1 hour' h, g x FROM generate_series(1, 200000) g;
 CREATE INDEX rk_w_h ON rk_w (h);
}
setup		{ VACUUM ANALYZE rk_o; }
setup		{ VACUUM ANALYZE rk_i; }
setup		{ VACUUM ANALYZE rk_w; }

teardown
{
 DROP TABLE rk_w;
 DROP TABLE rk_i;
 DROP TABLE rk_o;
}

session s1
setup
{
 SET enable_hashjoin = off; SET enable_mergejoin = off; SET enable_material = off; SET enable_memoize = off;
 SET enable_seqscan = off;
 SET plan_cache_mode = force_generic_plan;
 PREPARE k (timestamptz) AS SELECT count(*) FROM (SELECT x FROM rk_o o JOIN rk_i i ON i.id = o.id WHERE o.v LIKE '%m7' AND i.h >= $1 - interval '1 hour' LIMIT 100000) s;
 PREPARE a (int) AS SELECT count(*) FROM (SELECT x FROM rk_o o JOIN rk_i i ON i.id = o.id WHERE o.v LIKE '%m7' AND i.x = ANY (ARRAY[$1, $1 + 50]) LIMIT 100000) s;
 PREPARE z (text, int) AS SELECT count(*) FROM (SELECT x FROM rk_o o JOIN rk_i i ON i.id = o.id WHERE o.v LIKE $1 AND i.x > 1 / $2 LIMIT 100000) s;
}
step bitmap	{ SET enable_indexscan = off; SET enable_indexonlyscan = off; SET enable_bitmapscan = on; }
step index	{ SET enable_indexscan = on; SET enable_indexonlyscan = on; SET enable_bitmapscan = off; }
step join	{ SELECT count(*), min(x) FROM (SELECT x FROM rk_o o JOIN rk_i i ON i.id = o.id WHERE o.v LIKE '%m7' AND i.h >= date_trunc('hour', '2028-01-01 00:00+00'::timestamptz) LIMIT 100000) s; }
step or		{ SELECT count(*), min(x) FROM (SELECT x FROM rk_o o JOIN rk_i i ON i.id = o.id WHERE o.v LIKE '%m7' AND (i.h >= date_trunc('hour', '2028-01-01 00:00+00'::timestamptz) OR i.x = 6) LIMIT 100000) s; }
step and	{ SELECT count(*), min(x) FROM (SELECT x FROM rk_o o JOIN rk_i i ON i.id = o.id WHERE o.v LIKE '%m7' AND i.h >= date_trunc('hour', '2028-01-01 00:00+00'::timestamptz) AND i.x < 19000 LIMIT 100000) s; }
step left	{ SELECT count(*), count(x) FROM (SELECT x FROM rk_o o LEFT JOIN rk_i i ON i.id = o.id AND i.h >= date_trunc('hour', '2028-01-01 00:00+00'::timestamptz) LIMIT 100000) s; }
step sub	{ SELECT o.id, (SELECT x FROM rk_i i WHERE i.id = o.id AND i.h >= date_trunc('hour', '2028-01-01 00:00+00'::timestamptz) ORDER BY h LIMIT 1) FROM rk_o o WHERE o.v LIKE '%m7'; }
step lateral	{ SELECT o.id, l.n FROM rk_o o CROSS JOIN LATERAL (SELECT count(*) n FROM rk_i i WHERE i.id = o.id AND i.h >= date_trunc('hour', '2028-01-01 00:00+00'::timestamptz)) l WHERE o.v LIKE '%m7'; }
step param	{ EXECUTE k ('2028-01-01 01:00+00'); EXECUTE k ('2028-04-01 01:00+00'); EXECUTE k (NULL); }
step array	{ EXECUTE a (6); EXECUTE a (NULL); }
step closed	{ EXECUTE z ('none', 0); }
step raise	{ EXECUTE z ('%m7', 0); }
step ordered	{ DECLARE c CURSOR WITH HOLD FOR SELECT h, x FROM rk_w WHERE h >= date_trunc('hour', '2028-01-01 00:00+00'::timestamptz) ORDER BY h; FETCH 1 FROM c; MOVE ALL FROM c; CLOSE c; }
step rows	{ DO $$ DECLARE r record; n int := 0; s bigint := 0; BEGIN FOR r IN SELECT h, x FROM rk_w WHERE h >= date_trunc('hour', '2028-01-01 00:00+00'::timestamptz) ORDER BY h LOOP n := n + 1; s := s + r.x * (n % 7); END LOOP; RAISE NOTICE '% %', n, s; END $$; }
step explain	{ EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF) SELECT h, x FROM rk_w WHERE h >= date_trunc('hour', '2028-01-01 00:00+00'::timestamptz) ORDER BY h; }
teardown	{ DEALLOCATE ALL; RESET ALL; }

permutation bitmap join or and left sub lateral param array closed raise
permutation index join left sub lateral param array closed raise ordered rows explain
