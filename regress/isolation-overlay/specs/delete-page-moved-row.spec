# A DELETE of a whole table beside another session's update of a few rows.
# The rows are narrow, so each new version lies on the table's last page.
# The recheck follows it there while most of that page is still to be read
# by the scan: every row has to be deleted and counted once. A row deleted
# or moved to another key by the other session is met as well. Expected
# output is PostgreSQL's.

setup
{
 CREATE TABLE dp (k int, v int);
 INSERT INTO dp SELECT g, g FROM generate_series(1, 2000) g;
}
setup { VACUUM ANALYZE dp; }

teardown
{
 DROP TABLE dp;
}

session s1
setup		{ BEGIN ISOLATION LEVEL READ COMMITTED; }
step upd	{ UPDATE dp SET v = v + 1 WHERE k IN (5, 400, 900, 1500); }
step last	{ UPDATE dp SET v = v + 1 WHERE k = 2000; }
step del	{ DELETE FROM dp WHERE k IN (5, 900); }
step ins	{ INSERT INTO dp SELECT g, g FROM generate_series(2001, 2010) g; }
step c1	{ COMMIT; }
step r1	{ ROLLBACK; }

session s2
step all
{
 DO $$
 DECLARE n int;
 BEGIN
  DELETE FROM dp;
  GET DIAGNOSTICS n = ROW_COUNT;
  RAISE NOTICE 'deleted %', n;
 END $$;
}
step left	{ SELECT count(*), min(k), max(k) FROM dp; }

permutation upd all c1 left
permutation upd all r1 left
permutation last all c1 left
permutation del all c1 left
permutation del upd all c1 left
permutation ins upd all c1 left
