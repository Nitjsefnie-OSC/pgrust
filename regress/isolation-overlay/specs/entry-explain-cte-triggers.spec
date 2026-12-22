# EXPLAIN ANALYZE of statements whose program has several pipelines and whose writes fire triggers: every node is counted
# and every trigger printed with its calls, the relations in the order PostgreSQL opens them (the CTEs', then the main
# plan's). A write that only reads a CTE is among them.

setup
{
 CREATE TABLE et_par (id int PRIMARY KEY);
 CREATE TABLE et_chi (id int PRIMARY KEY, pid int REFERENCES et_par);
 CREATE TABLE et_log (id int PRIMARY KEY, pid int REFERENCES et_par);
 INSERT INTO et_par SELECT generate_series(1, 10);
 INSERT INTO et_chi SELECT g, g FROM generate_series(1, 10) g;
 CREATE FUNCTION et_keep() RETURNS trigger LANGUAGE plpgsql AS 'BEGIN RETURN new; END';
 CREATE TRIGGER et_b BEFORE UPDATE ON et_chi FOR EACH ROW EXECUTE FUNCTION et_keep();
 CREATE TRIGGER et_s AFTER UPDATE ON et_chi FOR EACH STATEMENT EXECUTE FUNCTION et_keep();
 ANALYZE et_par, et_chi, et_log;
}

teardown
{
 DROP TABLE et_log;
 DROP TABLE et_chi;
 DROP TABLE et_par;
 DROP FUNCTION et_keep();
}

session s1
setup		{ BEGIN; }
step cte	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 WITH u AS (UPDATE et_chi SET pid = 11 - pid RETURNING id) SELECT id FROM u WHERE id < 4;
}
step two	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 WITH u AS (UPDATE et_chi SET pid = 11 - pid RETURNING id), w AS (INSERT INTO et_log SELECT id, pid FROM et_chi RETURNING id)
 SELECT (SELECT count(*) FROM u), (SELECT count(*) FROM w);
}
step main	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 WITH u AS (UPDATE et_chi SET pid = 11 - pid RETURNING id, pid) INSERT INTO et_log SELECT id + 100, pid FROM u;
}
step reads	{
 EXPLAIN (ANALYZE, COSTS OFF, TIMING OFF, SUMMARY OFF, BUFFERS OFF)
 WITH r AS MATERIALIZED (SELECT * FROM et_chi) INSERT INTO et_log SELECT id + 200, pid FROM r;
}
teardown	{ ROLLBACK; }

permutation cte two main reads
