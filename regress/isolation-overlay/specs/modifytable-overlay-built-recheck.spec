# OVERLAY: an UPDATE whose target does not drive its rows (hashed on a join's build side here) carries no old row; the
# write site holds the SET cells alone and the host forms the new row over the version it fetches at the row's
# position. A row s1 changed concurrently is rechecked: the SET is recomputed over the newest version and the columns
# the statement does not assign (y, z) are that version's, so s1's change to y survives; a row s1 deleted is skipped.

setup
{
 CREATE TABLE ov_t (id int PRIMARY KEY, x int NOT NULL, y text NOT NULL, z int);
 INSERT INTO ov_t SELECT i, i, 'y' || i, CASE WHEN i % 3 = 0 THEN NULL ELSE i * 2 END FROM generate_series(1, 200) i;
 CREATE TABLE ov_s (id int, v int);
 INSERT INTO ov_s SELECT i, 7 FROM generate_series(1, 5000) i;
 ANALYZE ov_t, ov_s;
}

teardown
{
 DROP TABLE ov_t;
 DROP TABLE ov_s;
}

session s1
setup		{ BEGIN ISOLATION LEVEL READ COMMITTED; }
step s1x	{ UPDATE ov_t SET x = x + 1000 WHERE id = 10; }
step s1y	{ UPDATE ov_t SET y = 'moved', z = -1 WHERE id = 20; }
step s1d	{ DELETE FROM ov_t WHERE id = 30; }
step s1c	{ COMMIT; }

session s2
setup		{ SET enable_nestloop = off; SET enable_mergejoin = off; SET max_parallel_workers_per_gather = 0; BEGIN ISOLATION LEVEL READ COMMITTED; }
step s2u	{ UPDATE ov_t SET x = ov_t.x + ov_s.v FROM ov_s WHERE ov_s.id = ov_t.id; }
step s2c	{ COMMIT; }

session s3
setup		{ SET enable_nestloop = off; SET enable_mergejoin = off; SET max_parallel_workers_per_gather = 0; }
step s3p	{ EXPLAIN (COSTS OFF) UPDATE ov_t SET x = ov_t.x + ov_s.v FROM ov_s WHERE ov_s.id = ov_t.id; }
step s3sel	{ SELECT count(*), sum(x), sum(z), count(DISTINCT y) FROM ov_t; }
step s3row	{ SELECT id, x, y, z FROM ov_t WHERE id IN (9, 10, 20, 30, 40) ORDER BY id; }

permutation s3p s1c s2c
permutation s2u s2c s1c s3sel s3row
permutation s1x s1y s1d s2u s1c s2c s3sel s3row
