# The copy of a joined subquery's row that an UPDATE or DELETE keeps for
# EvalPlanQual, over a hash join the subquery probes: a windowed and a
# grouped subquery, a NULL column and a text of 9000 bytes in the row.
# All its columns are read above the join, so the copy is formed there
# (normalize's `late_row`), but in `whole`. The other session changes the
# row so that it still joins, joins no more, or fails the join's filter.
# The EXPLAIN steps pin the subquery as the probe side. Expected output is
# PostgreSQL's.

setup
{
 CREATE TABLE lt (k int PRIMARY KEY, v int, note text);
 CREATE TABLE ls (k int, ord int, amount numeric, txt text);
 CREATE TABLE lz (k int, z text);
 INSERT INTO lt SELECT g, g * 10, 'old' FROM generate_series(1, 4) g;
 INSERT INTO ls SELECT g % 50, g, CASE WHEN g % 50 <> 2 THEN g + 0.25 END, CASE WHEN g % 50 = 1 THEN repeat('x', 9000) || g WHEN g % 50 <> 3 THEN 't' || g END FROM generate_series(1, 400) g;
 INSERT INTO lz VALUES (1, 'one'), (3, 'three');
 ANALYZE lt; ANALYZE ls; ANALYZE lz;
}

teardown
{
 DROP TABLE lt, ls, lz;
}

session s1
setup		{ BEGIN ISOLATION LEVEL READ COMMITTED; }
step val	{ UPDATE lt SET v = v + 1; }
step key	{ UPDATE lt SET k = k + 100 WHERE k IN (1, 3); }
step swap	{ UPDATE lt SET k = 60 - k WHERE k = 2; }
step big	{ UPDATE lt SET v = 5000 WHERE k IN (1, 2); }
step c1	{ COMMIT; }

session s2
setup		{ SET enable_nestloop = off; SET enable_mergejoin = off; SET max_parallel_workers_per_gather = 0; }
step xwin	{ EXPLAIN (COSTS OFF) UPDATE lt SET v = lt.v + w.ord, note = left(w.txt, 1) || length(w.txt) || coalesce(w.amount::text, 'null') FROM (SELECT k, ord, amount, txt, row_number() OVER (PARTITION BY k ORDER BY ord DESC) rn FROM ls) w WHERE w.k = lt.k AND w.rn = 1 AND lt.v < 1000 * w.rn + w.ord; }
step win	{ UPDATE lt SET v = lt.v + w.ord, note = left(w.txt, 1) || length(w.txt) || coalesce(w.amount::text, 'null') FROM (SELECT k, ord, amount, txt, row_number() OVER (PARTITION BY k ORDER BY ord DESC) rn FROM ls) w WHERE w.k = lt.k AND w.rn = 1 AND lt.v < 1000 * w.rn + w.ord; }
step xgrp	{ EXPLAIN (COSTS OFF) UPDATE lt SET v = lt.v + w.n, note = w.total || right(w.t, 4) FROM (SELECT k, count(*) n, sum(amount) total, max(txt) t FROM ls GROUP BY k) w WHERE w.k = lt.k AND lt.v < 1000 * w.n - 5000; }
step grp	{ UPDATE lt SET v = lt.v + w.n, note = w.total || right(w.t, 4) FROM (SELECT k, count(*) n, sum(amount) total, max(txt) t FROM ls GROUP BY k) w WHERE w.k = lt.k AND lt.v < 1000 * w.n - 5000; }
step lft	{ UPDATE lt SET v = lt.v + w.n, note = coalesce(lz.z, 'none') || length(w.t) FROM (SELECT k, count(*) n, max(txt) t FROM ls GROUP BY k) w LEFT JOIN lz ON lz.k = w.k WHERE w.k = lt.k; }
step sem	{ UPDATE lt SET v = lt.v + w.n, note = 'sem' || length(w.t) FROM (SELECT k, count(*) n, max(txt) t FROM ls GROUP BY k) w WHERE w.k = lt.k AND EXISTS (SELECT FROM lz WHERE lz.k = w.k); }
step ant	{ UPDATE lt SET v = lt.v + w.n, note = 'ant' || length(w.t) FROM (SELECT k, count(*) n, max(txt) t FROM ls GROUP BY k) w WHERE w.k = lt.k AND NOT EXISTS (SELECT FROM lz WHERE lz.k = w.k); }
step whole	{ UPDATE lt SET note = md5(w::text) FROM (SELECT k, count(*) n, sum(amount) total, max(txt) t FROM ls GROUP BY k) w WHERE w.k = lt.k; }
step del	{ WITH d AS (DELETE FROM lt USING (SELECT k, count(*) n, sum(amount) total, max(txt) t FROM ls GROUP BY k) w WHERE w.k = lt.k AND lt.v < 1000 * w.n - 5000 RETURNING lt.k, lt.v, w.n, w.total, length(w.t)) SELECT * FROM d ORDER BY k; }

session s3
step sel	{ SELECT k, v, note FROM lt ORDER BY k; }

permutation xwin xgrp c1
permutation val win c1 sel
permutation key win c1 sel
permutation swap win c1 sel
permutation big win c1 sel
permutation val grp c1 sel
permutation key grp c1 sel
permutation swap grp c1 sel
permutation big grp c1 sel
permutation val lft c1 sel
permutation key lft c1 sel
permutation val sem c1 sel
permutation key sem c1 sel
permutation val ant c1 sel
permutation swap ant c1 sel
permutation val whole c1 sel
permutation key whole c1 sel
permutation val del c1 sel
permutation key del c1 sel
permutation big del c1 sel
