# CREATE TABLE AS over a program that runs a merge join's inner side ahead under a recheck licence (the CTE below can
# raise). Its receiver cannot start again, so the statement is started in plan order instead, and that form refuses the
# shape: the licensed program fills the table after all.

setup
{
 CREATE TABLE nf_a (f int NOT NULL, ln int[] NOT NULL);
 INSERT INTO nf_a SELECT g % 50, ARRAY[1, 200] FROM generate_series(1, 300) g;
 CREATE TABLE nf_r (f int, l int, x int NOT NULL, PRIMARY KEY (f, l));
 INSERT INTO nf_r SELECT g % 50, g, g % 11 FROM generate_series(1, 3000) g;
 ANALYZE nf_a, nf_r;
}

teardown
{
 DROP TABLE nf_t;
 DROP TABLE nf_a;
 DROP TABLE nf_r;
}

session s1
setup		{ SET enable_hashjoin = off; SET enable_nestloop = off; SET enable_hashagg = off; }
step fill	{
 CREATE TABLE nf_t AS
 WITH rq AS MATERIALIZED (
  SELECT f, l, 2 * x < lag(x) OVER (PARTITION BY f ORDER BY l) AS c, 10 / (x + 1) AS d FROM nf_r
 )
 SELECT a.f, r.d, count(*) AS n
   FROM (SELECT DISTINCT f, line FROM nf_a, unnest(ln) line) a JOIN rq r ON r.f = a.f AND r.l >= a.line
  GROUP BY 1, 2;
}
step sel	{ SELECT count(*), sum(f) AS f, sum(d) AS d, sum(n) AS n FROM nf_t; }

permutation fill sel
