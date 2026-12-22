# A merge join whose outer side is empty reads no row of its inner side: the inner is stored whole before the first joined
# row, so it waits for the outer's first row. The hashed SubPlan under the outer's Sort is planned after the inner and fills
# a store of its own.

setup
{
 CREATE TABLE me_o (id int, k int);
 CREATE TABLE me_i (id int, n int, PRIMARY KEY (id, n));
 INSERT INTO me_o SELECT i, i % 10 FROM generate_series(1, 1000) i;
 INSERT INTO me_i SELECT i / 10, i % 10 FROM generate_series(0, 19999) i;
}
setup		{ VACUUM ANALYZE me_o; }
setup		{ VACUUM ANALYZE me_i; }

teardown
{
 DROP TABLE me_o, me_i;
}

session s1
setup		{ BEGIN; SET LOCAL enable_hashjoin = off; SET LOCAL enable_nestloop = off; SET LOCAL enable_hashagg = off; SET LOCAL max_parallel_workers_per_gather = 0; }
step none	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 SELECT o.id, i.id FROM me_o o LEFT JOIN (SELECT id FROM me_i GROUP BY id) i ON i.id = o.id
 WHERE o.k = 11 AND o.id NOT IN (SELECT unnest(ARRAY[3,5]));
}
step nonerows	{
 SELECT count(*), sum(i.id) FROM me_o o LEFT JOIN (SELECT id FROM me_i GROUP BY id) i ON i.id = o.id
 WHERE o.k = 11 AND o.id NOT IN (SELECT unnest(ARRAY[3,5]));
}
step left	{
 SELECT count(*), sum(i.id) FROM me_o o LEFT JOIN (SELECT id FROM me_i GROUP BY id) i ON i.id = o.id
 WHERE o.k = 5 AND o.id NOT IN (SELECT unnest(ARRAY[3,5]));
}
step inner	{
 SELECT count(*), sum(i.id) FROM me_o o JOIN (SELECT id FROM me_i GROUP BY id) i ON i.id = o.id + 1500
 WHERE o.k = 5 AND o.id NOT IN (SELECT unnest(ARRAY[3,5]));
}
step anti	{
 SELECT count(*), sum(o.id) FROM me_o o WHERE o.k = 5
 AND NOT EXISTS (SELECT 1 FROM (SELECT id FROM me_i GROUP BY id OFFSET 0) i WHERE i.id = o.id + 1500);
}
teardown	{ ROLLBACK; }

permutation none nonerows left inner anti
