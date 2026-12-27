module

public import Mathlib

@[expose] public noncomputable section

namespace SelectiveQuartets

/-- Agreements indexed by lexicographically ordered pairs of cherries. -/
def agreements : List (List ℕ) :=
  [[5, 3, 3, 0, 1, 1, 0, 1, 1, 1, 1, 3, 1, 1, 3],
   [3, 5, 3, 1, 0, 1, 1, 1, 3, 0, 1, 1, 1, 3, 1],
   [3, 3, 5, 1, 1, 3, 1, 0, 1, 1, 0, 1, 3, 1, 1],
   [0, 1, 1, 5, 3, 3, 0, 1, 1, 1, 3, 1, 1, 3, 1],
   [1, 0, 1, 3, 5, 3, 1, 3, 1, 0, 1, 1, 1, 1, 3],
   [1, 1, 3, 3, 3, 5, 1, 1, 0, 1, 1, 0, 3, 1, 1],
   [0, 1, 1, 0, 1, 1, 5, 3, 3, 3, 1, 1, 3, 1, 1],
   [1, 1, 0, 1, 3, 1, 3, 5, 3, 1, 0, 1, 1, 1, 3],
   [1, 3, 1, 1, 1, 0, 3, 3, 5, 1, 1, 0, 1, 3, 1],
   [1, 0, 1, 1, 0, 1, 3, 1, 1, 5, 3, 3, 3, 1, 1],
   [1, 1, 0, 3, 1, 1, 1, 0, 1, 3, 5, 3, 1, 3, 1],
   [3, 1, 1, 1, 1, 0, 1, 1, 0, 3, 3, 5, 1, 1, 3],
   [1, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 5, 0, 0],
   [1, 3, 1, 3, 1, 1, 1, 1, 3, 1, 3, 1, 0, 5, 0],
   [3, 1, 1, 1, 3, 1, 1, 3, 1, 1, 1, 3, 0, 0, 5]]

def topology (i : ℕ) : ℕ :=
  [0,0,0,1,1,1,2,2,2,2,1,0,2,1,0][i]?.getD 0

def cherry04 (i : ℕ) : ℕ :=
  if 9 ≤ i ∧ i ≤ 11 then 1 else 0

/-- Number of orders of a sorted tuple. -/
def multiplicity (a b c d : ℕ) : ℕ :=
  if a = d then 1 else if a = c ∨ b = d then 4 else
    if a = b ∧ c = d then 6 else if a = b ∨ b = c ∨ c = d then 12 else 24

def guideTotal (a b c d j : ℕ) : ℕ :=
  let row := agreements[j]?.getD []
  row[a]?.getD 0 + row[b]?.getD 0 + row[c]?.getD 0 + row[d]?.getD 0

def edge01 (a b c d : ℕ) : Bool :=
  let score := guideTotal a b c d
  let best := max (score 0) (max (score 1) (score 2))
  (List.range 12).all fun i => score (i+3) ≤ best

/-- Base 100000 stores the selection counts, then the rejection counts,
in increasing order of the number of records containing cherry 04. -/
def censusTerm (a b c d : ℕ) : ℕ :=
  if edge01 a b c d then
    let power := cherry04 a + cherry04 b + cherry04 c + cherry04 d
    let reject := topology a = topology b ∧ topology b = topology c ∧ topology c = topology d
    multiplicity a b c d * 100000 ^ power * (if reject then 1 + 100000 ^ 5 else 1)
  else 0

def census : ℕ :=
  ((List.range 15).map fun d =>
    ((List.range (d+1)).map fun c =>
      ((List.range (c+1)).map fun b =>
        ((List.range (b+1)).map fun a => censusTerm a b c d).sum).sum).sum).sum

end SelectiveQuartets
