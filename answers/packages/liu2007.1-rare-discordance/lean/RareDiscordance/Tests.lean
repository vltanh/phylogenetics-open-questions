module

public import RareDiscordance.Concentration

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}

/-- `prop:diagnostics` The deficit test controls false rejection under locus-specific contamination. -/
theorem adequacy {X : Type*} [Fintype X] (p : X → ℝ) (hp : ProbabilityVector p)
    (R : Fin n → X → ℝ) (B : ℝ) (hr : ∀ i, ∃ e, (0 ≤ e ∧ e ≤ B) ∧ Compatible e p (R i))
    (scores : X → Fin n → Ω → ℝ) (η : ℝ) (hn : 0 < n) (hη : 0 < η ∧ η ≤ 1)
    (hi : ∀ j, iIndepFun (scores j) μ) (hm : ∀ j i, AEMeasurable (scores j i) μ)
    (hb : ∀ j i, ∀ᵐ w ∂μ, scores j i w ∈ Set.Icc 0 1)
    (he : ∀ j i, (∫ w, scores j i w ∂μ) = R i j) :
    μ.real (⋃ j, {w | ∑ i, scores j i w ≤ n * ((1 - B) * p j -
      Real.sqrt (Real.log (Fintype.card X / η) / (2 * n)))}) ≤ η := by
  obtain ⟨x,_⟩ := vector_support hp
  have hc : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  refine le_trans ?_ (calibrated_radius _ _ _ hc hn hη).le
  refine simultaneous μ scores 0 1 _ (fun j => (1 - B) * p j) hn zero_lt_one
    (Real.sqrt_nonneg _) hi hm hb ?_
  intro j i
  obtain ⟨e,⟨he₀,he₁⟩,h,hh,hfit⟩ := hr i
  rw [he, hfit, blend]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left he₁ 1) (hp.1 j)).trans
    (le_add_of_nonneg_right (mul_nonneg he₀ (hh.1 j)))

/-- `prop:diagnostics` Midpoint testing has an exponential error guarantee. -/
theorem pairwise_error (scores : Fin n → Ω → ℝ) (m M : ℝ) (hn : 0 < n) (hgap : M < m)
    (hi : iIndepFun scores μ) (hm : ∀ i, AEMeasurable (scores i) μ)
    (hb : ∀ i, ∀ᵐ w ∂μ, scores i w ∈ Set.Icc 0 1)
    (he : ∀ i, m ≤ ∫ w, scores i w ∂μ) :
    μ.real {w | ∑ i, scores i w ≤ n * ((m + M) / 2)} ≤
      Real.exp (-n * (m - M) ^ 2 / 2) := by
  have h := lower_deviation μ scores 0 1 m ((m - M) / 2) hn zero_lt_one
    (by linarith) hi hm hb he
  rw [show m - (m - M) / 2 = (m + M) / 2 by ring,
    show -2 * (n : ℝ) * ((m - M) / 2) ^ 2 / (1 - 0) ^ 2 = -n * (m - M) ^ 2 / 2 by ring] at h
  exact h

end RareDiscordance
