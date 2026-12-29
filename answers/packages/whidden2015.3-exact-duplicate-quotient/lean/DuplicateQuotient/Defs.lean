module
public import Mathlib
@[expose] public section
open scoped BigOperators ENNReal
open MeasureTheory
namespace DuplicateQuotient

noncomputable def mean {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card I

def signedFactor (r : ℝ) (s : Bool) : ℝ := if s then 1 + r else 1 - r

noncomputable def siteFactor {I E : Type*} [Fintype I] [Fintype E]
    (r : E → ℝ) (signs : I → E → Bool) : ℝ :=
  mean (fun i => ∏ e, signedFactor (r e) (signs i e))

noncomputable def twoSiteFactor {I E : Type*} [Fintype I] [Fintype E]
    (r : E → ℝ) (s t : I → E → Bool) : ℝ := siteFactor r s * siteFactor r t

noncomputable def deletionBound (m : ℕ) : ℝ := 4096 / (4096 + 2401 * (2 * (m : ℝ) - 2))

noncomputable def exponentialDeletionBound (m : ℕ) : ℝ := 64 / (64 + 49 * (2 * (m : ℝ) - 2))

def pairFactor (u v : ℝ) (s t : Bool) : ℝ :=
  if s then (if t then 1 + 2 * u + v else 1 - v)
  else (if t then 1 - v else 1 - 2 * u + v)

noncomputable def integratedPairFactor {I E : Type*} [Fintype I] [Fintype E]
    (u v : ℝ) (s t : I → E → Bool) : ℝ :=
  mean (fun i => ∏ e, pairFactor u v (s i e) (t i e))

abbrev ProfileChoices {K : Type*} (n a : K → ℕ) :=
  (c : K) → {s : Finset (Fin (n c)) // s.card = a c}

noncomputable def edgeMass {X C : Type*} [Fintype X] [DecidableEq C]
    (colour : X → C) (edge : X → X → ℝ) (c d : C) : ℝ :=
  ∑ x : {x // colour x = c}, ∑ y : {y // colour y = d}, edge x y

end DuplicateQuotient
