module

public import ExtraTaxon.Complete

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {X S E : Type} [Fintype X] [Fintype S] [Fintype E]

omit [Fintype S] in
/-- `lem:weights` Nonnegative weights and valid cut probabilities give nonnegative entries. -/
theorem cut_nonnegative (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (A : E → Set X) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (χ : X → S) :
    0 ≤ cutLaw π A p χ := by
  rw [cutLaw,Finset.sum_apply]
  apply Finset.sum_nonneg
  intro g _
  rw [Pi.smul_apply,smul_eq_mul]
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro e _
    unfold bernoulli
    split
    · exact (hp e).1
    · exact sub_nonneg.mpr (hp e).2
  · unfold law
    split
    · exact Finset.prod_nonneg fun _ _ => hπ _
    · exact le_rfl

omit [Fintype E] in
/-- `cor:score` A pair of independent patterns scores the squared residual in expectation. -/
theorem pair_score (π : S → ℝ) (x : (X → S) → ℝ) :
    (∑ χ, ∑ ψ, x χ * x ψ * entry π χ ψ) = pairing (equations X π x) (equations X π x) := by
  have h : pairing x (equations X π (equations X π x)) =
      pairing (equations X π x) (equations X π x) := sweep_symmetric _ _ _
  rw [equations_idempotent] at h
  rw [← h]
  change _ = ∑ χ, x χ * equations X π x χ
  simp_rw [equations_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  apply Finset.sum_congr rfl
  intro ψ _
  ring

omit [Fintype E] in
/-- `cor:score` The expected score vanishes precisely on the span. -/
theorem pair_zero (π : S → ℝ) (x : (X → S) → ℝ) :
    (∑ χ, ∑ ψ, x χ * x ψ * entry π χ ψ) = 0 ↔ x ∈ modelSpace X π := by
  rw [pair_score,pairing_zero,equations_zero]

end ExtraTaxon
