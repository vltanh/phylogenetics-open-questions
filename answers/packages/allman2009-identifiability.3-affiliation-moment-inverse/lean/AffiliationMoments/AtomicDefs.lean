import Mathlib

/-! Finite atomic observations used in the affiliation reconstruction. -/
namespace AffiliationMoments.Atomic

open scoped BigOperators

noncomputable def moment {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (k : ℕ) : ℝ := ∑ i, w i * x i ^ k

noncomputable def expectation {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (P : Polynomial ℝ) : ℝ := ∑ i, w i * P.eval (x i)

noncomputable def massAt {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (a : ℝ) : ℝ := by
  classical
  exact ∑ i, if x i = a then w i else 0

noncomputable def atomSet {ι : Type*} [Fintype ι] (x : ι → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image x

noncomputable def vanishing (s : Finset ℝ) : Polynomial ℝ :=
  ∏ a ∈ s, (Polynomial.X - Polynomial.C a)

/-- Multiplicity is encoded as a real integer, so zero-mass labels are excluded later. -/
noncomputable def multiplicity {ι : Type*} [Fintype ι] (p : ι → ℝ) (a : ℝ) : ℝ := by
  classical
  exact ∑ i, if p i = a then (1 : ℝ) else 0

end AffiliationMoments.Atomic
