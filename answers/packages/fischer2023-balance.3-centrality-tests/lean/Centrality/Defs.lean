module
public import Mathlib
@[expose] public section

namespace Centrality

inductive Tree where
  | leaf
  | fork (l r : Tree)
  deriving DecidableEq

abbrev V := List Bool

def vertices : Tree → List V
  | .leaf => [[]]
  | .fork l r => [] :: ((vertices l).map (false :: ·) ++ (vertices r).map (true :: ·))

def tips : Tree → ℕ
  | .leaf => 1
  | .fork l r => tips l + tips r

def comb : ℕ → Tree
  | 0 => .leaf
  | 1 => .leaf
  | k + 2 => .fork .leaf (comb (k + 1))

def perfect : ℕ → Tree
  | 0 => .leaf
  | k + 1 => .fork (perfect k) (perfect k)

def isComb : Tree → Bool
  | .leaf => true
  | .fork l r => (decide (l = .leaf) && isComb r) || (decide (r = .leaf) && isComb l)

/-- The extremal axioms, with the caterpillar recognized independently of child order. -/
def Balance {R : Type} [LE R] (f : Tree → R) : Prop :=
  (∀ t, f (comb (tips t)) ≤ f t ∧ (f (comb (tips t)) = f t ↔ isComb t = true)) ∧
  (∀ h t, tips t = 2 ^ h → f t ≤ f (perfect h) ∧ (f t = f (perfect h) ↔ t = perfect h))

def Imbalance {R : Type} [LE R] [Neg R] (f : Tree → R) : Prop := Balance (fun t => -f t)

inductive Agg where
  | max | min | mean | median | variance
  deriving DecidableEq

def average {R : Type} [Field R] (xs : List R) : R := xs.sum / xs.length

def insertOrdered {R : Type} [LinearOrder R] (x : R) : List R → List R
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertOrdered x ys

def orderedValues {R : Type} [LinearOrder R] : List R → List R
  | [] => []
  | x :: xs => insertOrdered x (orderedValues xs)

def aggregate {R : Type} [Field R] [LinearOrder R] (a : Agg) (xs : List R) : R :=
  let ordered := orderedValues xs
  match a with
  | .max => ordered.getLast?.getD 0
  | .min => ordered.head?.getD 0
  | .mean => average xs
  | .median => (ordered[xs.length / 2]?).getD 0
  | .variance => average (xs.map fun x => (x - average xs) ^ 2)

/-- The unique root path to a vertex consists of its address prefixes. An edge belongs to
    the path between two vertices exactly when its child is a nonempty prefix of exactly one. -/
def separates (e a b : V) : Bool :=
  e != [] && ((a.take e.length == e) != (b.take e.length == e))

def weightedCloseness {R : Type} [Field R] (t : Tree) (weight : V → R) (v : V) : R :=
  ((vertices t).map fun u =>
    (((vertices t).filter fun e => separates e u v).map weight).sum).sum⁻¹

def weightedAggregate {R : Type} [Field R] [LinearOrder R] (a : Agg) (weight : V → R) (t : Tree) : R :=
  aggregate a ((vertices t).map (weightedCloseness t weight))

abbrev close (a : Agg) (t : Tree) : ℚ := weightedAggregate a (fun _ => 1) t

def D : ℕ → Tree
  | 0 => perfect 2
  | k + 1 => .fork .leaf (D k)

def W := Tree.fork .leaf (.fork (comb 2) (.fork (comb 2) (comb 3)))

def closenessWitness (a : Agg) (imbalance : Bool) : Tree :=
  match a, imbalance with
  | .min, false => W
  | .min, true => D 0
  | .median, true => D 2
  | _, false => D 0
  | _, true => D 1

/-- The left and right sides of the root are ignored in the definition of a caterpillar. -/
def violatesCloseness (a : Agg) (imbalance : Bool) : Prop :=
  let t := closenessWitness a imbalance
  if a = .min ∧ imbalance = false then
    tips t = 8 ∧ t ≠ perfect 3 ∧ close a t = close a (perfect 3)
  else
    isComb t = false ∧
      (if imbalance then close a (comb (tips t)) ≤ close a t else close a t ≤ close a (comb (tips t)))

end Centrality
