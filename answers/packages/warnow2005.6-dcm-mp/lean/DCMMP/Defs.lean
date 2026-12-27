import Mathlib

open scoped BigOperators

namespace DCMMP

inductive Pair where
  | ab | ac | ad | bc | bd | cd
  deriving DecidableEq, Fintype

inductive Split where
  | ab | ac | ad
  deriving DecidableEq, Fintype

abbrev Site := Fin 4 → Fin 4
abbrev Alignment (L : ℕ) := Fin L → Site

def endpoints : Pair → Fin 4 × Fin 4
  | .ab => (0, 1)
  | .ac => (0, 2)
  | .ad => (0, 3)
  | .bc => (1, 2)
  | .bd => (1, 3)
  | .cd => (2, 3)

def informative (x : Site) : Split → Prop
  | .ab => x 0 = x 1 ∧ x 2 = x 3 ∧ x 0 ≠ x 2
  | .ac => x 0 = x 2 ∧ x 1 = x 3 ∧ x 0 ≠ x 1
  | .ad => x 0 = x 3 ∧ x 1 = x 2 ∧ x 0 ≠ x 1

noncomputable def transition (u : ℝ) (x y : Fin 4) : ℝ :=
  (1 - u) / 4 + if x = y then u else 0

noncomputable def siteProb (h s r : ℝ) (x : Site) : ℝ :=
  (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
    transition h a (x 0) * transition s a (x 1) *
      transition r a b * transition h b (x 2) * transition s b (x 3)

noncomputable def splitProb (h s r : ℝ) (q : Split) : ℝ := by
  classical
  exact ∑ x : Site, if informative x q then siteProb h s r x else 0

noncomputable def fidelity (h s r : ℝ) : Pair → ℝ
  | .ab | .cd => h * s
  | .ac => h ^ 2 * r
  | .ad | .bc => h * s * r
  | .bd => s ^ 2 * r

noncomputable def mismatch (h s r : ℝ) (p : Pair) : ℝ :=
  3 * (1 - fidelity h s r p) / 4

noncomputable def empiricalMismatch {L : ℕ} (x : Alignment L) (p : Pair) : ℝ :=
  let (i, j) := endpoints p
  (∑ l : Fin L, if x l i = x l j then 0 else (1 : ℝ)) / L

noncomputable def secondIfAcLargest (m : Pair → ℝ) : ℝ :=
  max (max (m .ab) (m .ad)) (max (m .bc) (max (m .bd) (m .cd)))

def GoodThreshold (m : Pair → ℝ) : Prop :=
  m .ac < 3 / 4 ∧ ∀ p : Pair, p ≠ .ac → m p < m .ac

noncomputable def splitCount {L : ℕ} (x : Alignment L) (q : Split) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin L)).filter (fun i => informative (x i) q)).card

/-- Requires a candidate from an exact MP refinement of the penultimate-threshold star
when the distances defining that star are available. -/
def HasStarRefinement (c : (L : ℕ) → Alignment L → Finset Split) : Prop :=
  ∀ L x, 0 < L → GoodThreshold (empiricalMismatch x) →
    ∃ q ∈ c L x, ∀ v : Split, splitCount x v ≤ splitCount x q

def SelectsMP (c : (L : ℕ) → Alignment L → Finset Split)
    (output : (L : ℕ) → Alignment L → Split) : Prop :=
  ∀ L x, output L x ∈ c L x ∧
    ∀ q ∈ c L x, splitCount x q ≤ splitCount x (output L x)

noncomputable def critical (h s : ℝ) : ℝ :=
  2 * h * s * (1 + h * s) / ((s - h) ^ 2 + 2 * h * s * (1 + h * s))

noncomputable def correctProb (h s r : ℝ)
    (output : (L : ℕ) → Alignment L → Split) (L : ℕ) (q : Split) : ℝ :=
  ∑ x : Alignment L,
    if output L x = q then ∏ l : Fin L, siteProb h s r (x l) else 0

noncomputable def withinSum (m : Pair → ℝ) : Split → ℝ
  | .ab => m .ab + m .cd
  | .ac => m .ac + m .bd
  | .ad => m .ad + m .bc

noncomputable def quartetRegret (m : Pair → ℝ) (q : Split) : ℝ :=
  withinSum m q - min (withinSum m .ab) (min (withinSum m .ac) (withinSum m .ad))

end DCMMP
