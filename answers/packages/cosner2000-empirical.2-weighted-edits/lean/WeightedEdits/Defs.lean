import Mathlib

namespace WeightedEdits

def invert (word : List ℤ) : List ℤ := word.reverse.map Neg.neg

def ceilThird (b : ℕ) : ℕ := (b + 2) / 3

def independentCost (r t i : ℚ) (nr nt ni : ℕ) : ℚ :=
  r * nr + t * nt + i * ni


def swapInvertLeft (blocks : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (blocks.2, invert blocks.1)

abbrev Triple := List ℤ × List ℤ × List ℤ

/-- The partition in each name specifies adjacent groups. The final letter
    specifies which group to reverse and negate during the exchange. -/
inductive Exchange
  | abL | abR | bcL | bcR | a_bcL | a_bcR | ab_cL | ab_cR

def exchange (blocks : Triple) (move : Exchange) : Triple :=
  let (a,b,c) := blocks
  match move with
  | .abL => (b, invert a, c)
  | .abR => (invert b, a, c)
  | .bcL => (a, c, invert b)
  | .bcR => (a, invert c, b)
  | .a_bcL => (b, c, invert a)
  | .a_bcR => (invert c, invert b, a)
  | .ab_cL => (c, invert b, invert a)
  | .ab_cR => (invert c, a, b)

def reorder (a b c : List ℤ) (order : Fin 6) : Triple :=
  ![(a,b,c), (a,c,b), (b,a,c), (b,c,a), (c,a,b), (c,b,a)] order

def oriented (reverse : Bool) (a : List ℤ) : List ℤ :=
  if reverse then invert a else a

end WeightedEdits
