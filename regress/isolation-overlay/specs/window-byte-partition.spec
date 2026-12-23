# A window's PARTITION BY text needs equal keys side by side, in any order. Where the collation is deterministic, equal
# means the same bytes, so the planner sorts by bytes. A query that also wants the locale's order keeps one sort by it.

setup
{
 CREATE COLLATION wb_en (provider = libc, locale = 'en_US.utf8');
 CREATE TABLE wb (id int, en text COLLATE wb_en);
 INSERT INTO wb SELECT i, k FROM generate_series(1, 6000) i, LATERAL (SELECT (ARRAY['ab', 'AB', 'a-b', 'b', NULL, 'Ab'])[1 + i % 6] || (i % 500)) x(k);
}
setup		{ VACUUM ANALYZE wb; }

teardown
{
 DROP TABLE wb;
 DROP COLLATION wb_en;
}

session s1
setup		{ BEGIN; SET LOCAL max_parallel_workers_per_gather = 0; }
step bytes	{ EXPLAIN (COSTS OFF) SELECT count(*), sum(id) FROM (SELECT id, row_number() OVER (PARTITION BY en ORDER BY id DESC) AS n FROM wb) w WHERE n = 1; }
step byterows	{ SELECT count(*), sum(id) FROM (SELECT id, row_number() OVER (PARTITION BY en ORDER BY id DESC) AS n FROM wb) w WHERE n = 1; }
step ordered	{ EXPLAIN (COSTS OFF) SELECT en, count(*) OVER (PARTITION BY en) FROM wb ORDER BY en; }
step orderrows	{ SELECT DISTINCT ON (en) en, count(*) OVER (PARTITION BY en) FROM wb ORDER BY en LIMIT 6; }
step two	{ EXPLAIN (COSTS OFF) SELECT sum(n), sum(m) FROM (SELECT row_number() OVER (PARTITION BY en ORDER BY id) AS n, count(*) OVER (PARTITION BY en) AS m FROM wb) w; }
step tworows	{ SELECT sum(n), sum(m) FROM (SELECT row_number() OVER (PARTITION BY en ORDER BY id) AS n, count(*) OVER (PARTITION BY en) AS m FROM wb) w; }
teardown	{ ROLLBACK; }

permutation bytes byterows ordered orderrows two tworows
