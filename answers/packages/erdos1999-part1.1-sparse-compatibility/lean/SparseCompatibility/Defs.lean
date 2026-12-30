import Mathlib

/-!
Finite definitions shared verbatim with the independent Palomar challenge.
All probabilities are finite sums of nonnegative real weights.  The product law
below is the iid site law, not an assumed concentration or independence axiom.
-/

namespace SparseCompatibility

open scoped BigOperators

noncomputable def mass {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if P ω then w ω else 0

noncomputable def iidWeight {I A : Type*} [Fintype I]
    (p : A → ℝ) (z : I → A) : ℝ := ∏ i, p (z i)

noncomputable def occurrences {I A : Type*} [Fintype I]
    (z : I → A) (a : A) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => z i = a)

noncomputable def count {I A : Type*} [Fintype I]
    (z : I → A) (a : A) : ℕ := (occurrences z a).card

def separated {I A : Type*} [Fintype I]
    (z : I → A) (good bad : Finset A) : Prop :=
  (∀ a ∈ good, 3 ≤ count z a) ∧ (∀ a ∈ bad, count z a < 3)

noncomputable def block (l : ℕ) (b : Fin 3) : Finset (Fin 3 × Fin l) := by
  classical
  exact Finset.univ.image (fun j : Fin l => (b, j))

def missing {A : Type*} (l : ℕ) (good : Finset A)
    (z : Fin 3 × Fin l → A) : Prop :=
  ∃ a ∈ good, ∃ b : Fin 3, ∀ j : Fin l, z (b, j) ≠ a

def repeated {I A : Type*} [Fintype I] (bad : Finset A)
    (z : I → A) : Prop :=
  ∃ S ∈ (Finset.univ : Finset I).powersetCard 3,
    ∃ a ∈ bad, ∀ i ∈ S, z i = a

/-- Contribution of a proposed split set to a sample's compatibility score. -/
def votes {A : Type*} [DecidableEq A] {k : ℕ} (S : Finset A) (z : Fin k → A) : ℕ :=
  ∑ i, if z i ∈ S then 1 else 0

end SparseCompatibility
