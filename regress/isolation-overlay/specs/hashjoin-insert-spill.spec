# An INSERT that writes the groups of a hash join spills the join's build past the memory share: the groups of the spilled
# partitions reach the write with the others. Into a table apart, into the join's own table, over a key that exists, from
# a sort, from a CTE beside another INSERT, and with RETURNING.

setup
{
 CREATE TABLE is_p (fid int, ln int, cost float8, PRIMARY KEY (fid, ln));
 CREATE TABLE is_r (fid int, ln int, n int, pad text, PRIMARY KEY (fid, ln));
 CREATE TABLE is_f (fid int PRIMARY KEY, v text);
 CREATE TABLE is_o (v text PRIMARY KEY, c int8, cost float8);
 CREATE TABLE is_l (n int8);
 INSERT INTO is_p SELECT i / 200, i % 200, i % 1000 / 8.0 FROM generate_series(0, 299999) i WHERE i % 7 <> 0;
 INSERT INTO is_r SELECT i / 200, i % 200, i % 1009, 'pad' || i FROM generate_series(0, 299999) i;
 INSERT INTO is_f SELECT i, 'f' || i % 700 FROM generate_series(0, 1499) i WHERE i % 5 <> 0;
}
setup		{ ANALYZE is_p, is_r, is_f; }

teardown
{
 DROP TABLE is_p, is_r, is_f, is_o, is_l;
}

session s1
setup		{ BEGIN; SET LOCAL enable_mergejoin = off; SET LOCAL enable_nestloop = off; SET LOCAL work_mem = '1MB'; }
step groups	{
 INSERT INTO is_o SELECT f.v, count(*), sum(p.cost) FROM is_r r LEFT JOIN is_p p ON p.fid = r.fid AND p.ln = r.ln JOIN is_f f ON f.fid = r.fid GROUP BY f.v;
}
step again	{
 INSERT INTO is_o SELECT f.v, count(*), sum(p.cost) FROM is_r r JOIN is_p p ON p.fid = r.fid AND p.ln = r.ln JOIN is_f f ON f.fid = r.fid GROUP BY f.v
 ON CONFLICT (v) DO UPDATE SET c = is_o.c + excluded.c, cost = is_o.cost + excluded.cost;
}
step own	{
 INSERT INTO is_p SELECT r.fid + 10000, r.ln, max(p.cost) FROM is_r r JOIN is_p p ON p.fid = r.fid AND p.ln = r.ln GROUP BY r.fid, r.ln;
}
step sorted	{
 INSERT INTO is_l SELECT r.n FROM is_r r JOIN is_p p ON p.fid = r.fid AND p.ln = r.ln ORDER BY r.n DESC, r.fid, r.ln LIMIT 90000;
}
step cte	{
 WITH l AS (INSERT INTO is_l SELECT count(*) FROM is_f RETURNING n)
 INSERT INTO is_o SELECT 'n' || r.n, count(*) + min(l.n), sum(p.cost) FROM is_r r JOIN is_p p ON p.fid = r.fid AND p.ln = r.ln CROSS JOIN l GROUP BY r.n;
}
step ret	{
 WITH w AS (INSERT INTO is_l SELECT sum(r.n) FROM is_r r JOIN is_p p ON p.fid = r.fid AND p.ln = r.ln GROUP BY r.fid RETURNING n)
 SELECT count(*), sum(n) FROM w;
}
step direct	{ INSERT INTO is_l SELECT r.n FROM is_r r JOIN is_p p ON p.fid = r.fid AND p.ln = r.ln; }
step sums	{
 SELECT (SELECT row(count(*), sum(c), sum(cost)) FROM is_o) o, (SELECT row(count(*), sum(fid), sum(cost)) FROM is_p) p, (SELECT row(count(*), sum(n)) FROM is_l) l;
}
teardown	{ ROLLBACK; }

permutation groups sums again sums own sums sorted sums cte sums ret sums direct sums
