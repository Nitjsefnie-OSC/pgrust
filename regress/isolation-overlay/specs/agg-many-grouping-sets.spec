# CUBE over six columns: 64 groupings of a few rows each, their tables alive together under one sort. Each holds what its
# groups take; when each kept hash_mem to the end, the statement ran out of its memory grant.

setup
{
 CREATE TABLE mgs (id int, a int, b int, c int, d bigint);
 INSERT INTO mgs SELECT i, i % 7, nullif(i % 11, 3), i % 5, i % 13 FROM generate_series(1, 30000) i;
 ANALYZE mgs;
}

teardown
{
 DROP TABLE mgs;
}

session s1
step cube	{
 SELECT a, b, c, d, id % 2 AS e, id % 3 AS f, count(*), grouping(a, b, c, d, id % 2, id % 3) FROM mgs WHERE id < 400
 GROUP BY CUBE (a, b, c, d, id % 2, id % 3) ORDER BY 8 DESC, 1, 2, 3, 4, 5, 6 LIMIT 20;
}
step sum	{
 SELECT count(*), sum(n), sum(g) FROM (SELECT count(*) AS n, grouping(a, b, c, d, id % 2, id % 3) AS g FROM mgs WHERE id < 400
 GROUP BY CUBE (a, b, c, d, id % 2, id % 3)) q;
}

permutation cube sum
