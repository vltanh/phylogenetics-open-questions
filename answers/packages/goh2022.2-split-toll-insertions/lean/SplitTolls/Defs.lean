module
public import Mathlib
@[expose] public section

namespace SplitTolls
open scoped BigOperators

/-- A choice of planar representatives for an unordered shape. -/
inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b

/-- One entry per edge entering a vertex, including the stem above the root. -/
def insertions : Tree → List Tree
  | .leaf => [.fork .leaf .leaf]
  | .fork a b =>
    .fork (.fork a b) .leaf ::
      ((insertions a).map (fun u => .fork u b) ++ (insertions b).map (fun v => .fork a v))

abbrev Toll := ℕ → ℕ → ℚ

def symmetric (f : Toll) := ∀ a b, f a b = f b a

def score (f : Toll) : Tree → ℚ
  | .leaf => 0
  | .fork a b => score f a + score f b + f (leaves a) (leaves b)

abbrev State := Toll × ℚ × ℚ

def observe (x : State) (t : Tree) : ℚ :=
  score x.1 t + x.2.1 * leaves t + x.2.2

def stepToll (f : Toll) (a b : ℕ) : ℚ :=
  (2 * (a : ℚ) - 1) * (f (a+1) b - f a b) +
  (2 * (b : ℚ) - 1) * (f a (b+1) - f a b) + f (a+b) 1

def op (x : State) : State :=
  (stepToll x.1, x.1 1 1 + 2*x.2.1, -x.2.1)

def growMean (f : Tree → ℚ) : ℕ → Tree → ℚ
  | 0, t => f t
  | r+1, t => ((insertions t).map (growMean f r)).sum / ((insertions t).length : ℚ)

/-- Coefficient representation of a symmetric rational polynomial of total degree at most D. -/
def polynomialState (D : ℕ) (x : State) : Prop :=
  symmetric x.1 ∧ ∃ c : ℕ → ℕ → ℚ, ∀ a b,
    x.1 a b = ∑ i ∈ Finset.range (D+1), ∑ j ∈ Finset.range (D-i+1),
      c i j * (a : ℚ)^i * (b : ℚ)^j

def bound (D : ℕ) := max 2 (2*D+1)

def projection (D lam : ℕ) (x : State) : State :=
  (((List.range (bound D + 1)).filter (fun mu => mu != lam)).foldl
    (fun y mu =>
      ((1 : ℚ) / ((lam : ℚ) - mu)) • (op y - (mu : ℚ) • y)) x

def multiplier (n r lam : ℕ) : ℚ :=
  ∏ i ∈ Finset.range r,
    (2 * ((n+i : ℕ) : ℚ) - 1 + lam) / (2 * ((n+i : ℕ) : ℚ) - 1)

def evenScore (p : ℕ) (a b : ℕ) : ℚ := ((a : ℚ) - b)^p

end SplitTolls
