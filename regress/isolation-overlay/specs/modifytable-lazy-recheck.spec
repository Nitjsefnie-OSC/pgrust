# LAZY-RECHECK: an UPDATE whose rows reach the write through a plan shape with no served EvalPlanQual recheck (here the
# target joined to two relations that are joined to each other, PostgreSQL's Merge Join over a Sort over a Merge Join:
# upstream issue 157's first case, refused before as 'a write target without a single producer chain') runs with no
# recheck. With no concurrent change its rows are PostgreSQL's. A row s1 changed concurrently, which PostgreSQL
# rechecks and writes, stops the statement here with SQLSTATE 40001 and nothing written: the accepted divergence, in
# place of the refusal before the first row.

setup
{
 CREATE TABLE lz_t (id int, k int, v int);
 INSERT INTO lz_t SELECT i, i % 50, 0 FROM generate_series(1, 5000) i;
 CREATE TABLE lz_a (k int, chat int);
 INSERT INTO lz_a SELECT i % 50, i FROM generate_series(1, 400) i;
 CREATE TABLE lz_c (id int, tid int);
 INSERT INTO lz_c SELECT i, i FROM generate_series(1, 400) i;
 ANALYZE lz_t, lz_a, lz_c;
}

teardown
{
 DROP TABLE lz_t;
 DROP TABLE lz_a;
 DROP TABLE lz_c;
}

session s1
setup		{ BEGIN ISOLATION LEVEL READ COMMITTED; }
step s1u	{ UPDATE lz_t SET v = v + 100 WHERE id = 10; }
step s1c	{ COMMIT; }

session s2
setup		{ SET enable_hashjoin = off; SET max_parallel_workers_per_gather = 0; BEGIN ISOLATION LEVEL READ COMMITTED; }
step s2u	{ UPDATE lz_t SET v = v + 1 FROM lz_a a, lz_c c WHERE c.id = a.chat AND a.k = lz_t.k AND c.tid = lz_t.id; }
step s2c	{ COMMIT; }

session s3
setup		{ SET enable_hashjoin = off; SET max_parallel_workers_per_gather = 0; }
step s3p	{ EXPLAIN (COSTS OFF) UPDATE lz_t SET v = v + 1 FROM lz_a a, lz_c c WHERE c.id = a.chat AND a.k = lz_t.k AND c.tid = lz_t.id; }
step s3sel	{ SELECT count(*), sum(v), count(*) FILTER (WHERE v > 0) FROM lz_t; }
step s3row	{ SELECT id, k, v FROM lz_t WHERE id IN (9, 10, 11) ORDER BY id; }

permutation s3p s1c s2c
permutation s2u s2c s1c s3sel s3row
permutation s1u s2u s1c s2c s3sel s3row
