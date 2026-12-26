import Mathlib

open scoped BigOperators

namespace QuartetLikelihood

abbrev Leaf := Fin 4
abbrev Split := Fin 3
abbrev Pattern := Fin 3 → Bool
abbrev FullPattern := Leaf → Bool
abbrev Row := Pattern → ℝ

noncomputable section

def sign (x : Pattern) (i : Leaf) : ℝ :=
  Fin.cases 1 (fun j => if x j then -1 else 1) i

def pairCharacter (x : Pattern) (i j : Leaf) : ℝ :=
  sign x i * sign x j

def parity (x : Pattern) : ℝ :=
  ∏ i : Leaf, sign x i

def side (T : Split) (i : Leaf) : Prop :=
  i.val = 0 ∨ i.val = T.val+1

def modelProb (T : Split) (a : Leaf → ℝ) (s : ℝ) : Row := by
  classical
  exact fun x => (1 + (∑ i : Leaf, ∑ j : Leaf,
    if i < j then a i * a j * (if (side T i ↔ side T j) then 1 else 1-s)
      * pairCharacter x i j else 0) + (∏ i : Leaf, a i) * parity x) / 8

def star (a : Leaf → ℝ) : Row :=
  modelProb 0 a 0

def pairMoment (p : Row) (i j : Leaf) : ℝ :=
  ∑ x : Pattern, p x * pairCharacter x i j

def parityMoment (p : Row) : ℝ :=
  ∑ x : Pattern, p x * parity x

def observedProb (r : Leaf → Leaf → ℝ) (c : ℝ) : Row := fun x =>
  (1 + (∑ i : Leaf, ∑ j : Leaf, if i < j then r i j * pairCharacter x i j else 0)
    + c * parity x) / 8

def positiveLaw (p : Row) : Prop :=
  (∀ x, 0 < p x) ∧ (∑ x : Pattern, p x) = 1

def fold (x : FullPattern) : Pattern :=
  fun i => x i.succ != x 0

def tripleMass (p : Row) (omitted : Leaf) (y : FullPattern) : ℝ := by
  classical
  exact ∑ x : FullPattern,
    if ∀ i, i ≠ omitted → x i = y i then p (fold x) / 2 else 0

def logLikelihood (f p : Row) : ℝ :=
  ∑ x : Pattern, f x * Real.log (p x)

/-- The admissible parameter cube, restricted to positive laws for positive observations. -/
def admissible (T : Split) (a : Leaf → ℝ) (s : ℝ) : Prop :=
  (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧ positiveLaw (modelProb T a s)

def profile (T : Split) (f : Row) : ℝ :=
  sSup {v | ∃ a s, admissible T a s ∧ logLikelihood f (modelProb T a s) = v}

def inner (p u v : Row) : ℝ :=
  ∑ x : Pattern, u x * v x / p x

def pendantDirection (a : Leaf → ℝ) (i : Leaf) : Row := fun x =>
  ((∑ j : Leaf, if j = i then 0 else a j * pairCharacter x i j) +
    (∏ j : Leaf, if j = i then 1 else a j) * parity x) / 8

def splitDirection (a : Leaf → ℝ) (T : Split) : Row := by
  classical
  exact fun x => -(∑ i : Leaf, ∑ j : Leaf, if i < j ∧ ¬ (side T i ↔ side T j) then
    a i * a j * pairCharacter x i j else 0) / 8

def gram (a : Leaf → ℝ) : Matrix Leaf Leaf ℝ :=
  fun i j => inner (star a) (pendantDirection a i) (pendantDirection a j)

def residual (a : Leaf → ℝ) (T : Split) : Row := fun x =>
  let rhs := fun i => inner (star a) (pendantDirection a i) (splitDirection a T)
  let weights := ((gram a)⁻¹).mulVec rhs
  splitDirection a T x - ∑ i : Leaf, weights i * pendantDirection a i x

def gain (f : Row) (a : Leaf → ℝ) (T : Split) : ℝ :=
  let r := residual a T
  (max 0 (inner (star a) (f-star a) r))^2 / (2 * inner (star a) r r)

def starFit (f : Row) : Leaf → ℝ := fun i =>
  let d := fun j k => -Real.log (pairMoment f j k)
  let total := (∑ j : Leaf, ∑ k : Leaf, if j < k then d j k else 0) / 3
  Real.exp (-( (∑ j : Leaf, if i = j then 0 else d i j) - total) / 2)

def exampleStar : Leaf → ℝ :=
  fun i => if i.val < 2 then 1/4 else 1/2

def exampleDirection (positive : Bool) : Row := fun x =>
  (-pairCharacter x 0 2 + pairCharacter x 2 3 +
    (if positive then 3 else -3) * parity x) / 8

def «example» (positive : Bool) (e : ℝ) : Row :=
  star exampleStar + e • exampleDirection positive

def fromCounts (counts : Pattern → ℕ) : Row := fun x =>
  (counts x : ℝ) / ((∑ y : Pattern, (counts y : ℝ)))

def rowSum {n : ℕ} (d : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, if i = j then 0 else d i j

def pairProjection {n : ℕ} (D : Fin n → Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, if k = i ∨ k = j then 0 else 2*D i j k

end

end QuartetLikelihood
