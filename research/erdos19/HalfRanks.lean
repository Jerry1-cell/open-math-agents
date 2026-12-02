import Std

namespace E19Half

-- U is indexed locally by 0 through 11. Each of the first nine block
-- vertices is attached to two disjoint outside pairs, listed consecutively.
def pairs : List (Nat × Nat) := [(7, 10), (5, 11), (5, 9), (6, 7), (9, 11), (6, 8), (6, 10), (5, 8), (5, 10), (8, 11), (6, 11), (8, 9), (8, 10), (5, 7), (7, 11), (6, 9), (10, 11), (7, 9)]
def rows : List (List Nat) := [[3, 2, 0, 1, 6, 8, 4, 9], [0, 4, 1, 3, 8, 11, 2, 10], [2, 1, 4, 5, 3, 0, 7, 10], [11, 4, 7, 0, 1, 9, 3, 2], [3, 2, 4, 9, 7, 6, 1, 0], [2, 1, 3, 4, 0, 10, 5, 7], [11, 4, 9, 1, 6, 2, 0, 3], [8, 5, 4, 1, 2, 3, 10, 0], [4, 0, 6, 3, 2, 5, 1, 8], [4, 2, 1, 7, 6, 3, 11, 10, 5, 0, 9, 8], [0, 1, 11, 6, 8, 10, 5, 3, 4, 7, 2, 9], [3, 7, 4, 6, 5, 10, 0, 11, 9, 8, 1, 2]]
def cols : List (List Nat) := [[4, 7, 9, 6, 2, 5, 11, 3, 0, 8, 1, 10], [11, 4, 8, 3, 0, 6, 7, 1, 2, 5, 9, 10], [11, 10, 3, 1, 6, 7, 8, 0, 4, 2, 5, 9], [6, 3, 7, 10, 2, 1, 8, 9, 5, 0, 4, 11], [0, 10, 5, 2, 4, 7, 1, 3, 6, 8, 11, 9], [5, 9, 8, 10, 2, 11, 7], [4, 0, 6, 8, 9, 10, 11], [5, 10, 2, 4, 3, 9, 11], [9, 8, 11, 0, 1, 10, 7], [10, 9, 0, 11, 3, 4, 6], [1, 2, 7, 5, 9, 10, 11], [1, 11, 9, 3, 6, 10]]

def cross (x y : Nat) : Bool :=
  !(pairs.drop (2*x) |>.take 2 |>.any (fun p => p.1 == y || p.2 == y))

def lower (x y : Nat) : Nat :=
  23 - (if x < 9 then 2 else 0) - (if y < 5 then 10 else 11)

def valid : Bool := (List.range 12).all fun x =>
  (List.range 12).all fun y =>
    let r := rows[x]!
    let c := cols[y]!
    r.Nodup && c.Nodup && (r.contains y == cross x y) &&
      (c.contains x == cross x y) &&
      (!cross x y || decide (r.idxOf y + c.idxOf x < lower x y))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ranks_valid : valid = true := by decide

#print axioms ranks_valid
end E19Half
