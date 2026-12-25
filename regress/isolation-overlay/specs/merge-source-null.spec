# MERGE .. RETURNING of a BY SOURCE action that a row takes after another
# session's update parted it from its source row: the source's columns are
# NULL (PostgreSQL 188ba23, a fix behind 18.7). Also where the action
# deletes.

setup
{
 CREATE TABLE src (id int, val text);
 CREATE TABLE tgt (id int, val text);
 INSERT INTO src VALUES (2, 's2');
 INSERT INTO tgt VALUES (1, 't1'), (2, 't2');
}

teardown
{
 DROP TABLE src, tgt;
}

session s1
step b1 { BEGIN ISOLATION LEVEL READ COMMITTED; }
step u1 { UPDATE tgt SET id = 22, val = val||' updated' WHERE id = 2; }
step c1 { COMMIT; }

session s2
step m2 {
  WITH m AS (
    MERGE INTO tgt t USING src s ON t.id = s.id
      WHEN MATCHED THEN UPDATE SET val = t.val||' matched '||s.val
      WHEN NOT MATCHED BY SOURCE THEN UPDATE SET val = t.val||' not matched'
      RETURNING merge_action(), s.*, t.*
  )
  SELECT * FROM m ORDER BY 4;
}
step d2 {
  MERGE INTO tgt t USING src s ON t.id = s.id
    WHEN MATCHED THEN UPDATE SET val = t.val||' matched '||s.val
    WHEN NOT MATCHED BY SOURCE AND t.id > 2 THEN DELETE
    RETURNING merge_action(), s.*, t.*;
}
step s2 { SELECT * FROM tgt ORDER BY id; }

permutation u1 m2 s2
permutation b1 u1 m2 c1 s2
permutation b1 u1 d2 c1 s2
