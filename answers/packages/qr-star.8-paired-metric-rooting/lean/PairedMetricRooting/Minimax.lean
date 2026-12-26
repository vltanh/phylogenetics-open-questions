module
public import PairedMetricRooting.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

theorem common_observation_risk (n m : ℕ) (length success₁ success₂ err₁ err₂ : ℝ)
    (hs₁ : success₁ ≤ 1) (hs₂ : success₂ ≤ 1) (hs : success₁ + success₂ ≤ 1)
    (he₁ : commonAtomMass n length ^ m * (1 - success₁) ≤ err₁)
    (he₂ : commonAtomMass n length ^ m * (1 - success₂) ≤ err₂) :
    commonAtomMass n length ^ m / 2 ≤ max err₁ err₂ := by
  have hm : 0 ≤ commonAtomMass n length ^ m :=
    pow_nonneg (le_max_left 0 _) _
  rcases hm.eq_or_lt with zero | pos
  · have e₁ := (mul_nonneg hm (sub_nonneg.mpr hs₁)).trans he₁
    have e₂ := (mul_nonneg hm (sub_nonneg.mpr hs₂)).trans he₂
    rw [← zero, zero_div]
    exact (le_min e₁ e₂).trans min_le_max
  · have hmass := mul_le_mul_of_nonneg_left hs pos.le
    linarith only [hmass, he₁, he₂, le_max_left err₁ err₂, le_max_right err₁ err₂]

theorem three_root_prior (success reference : Fin 3 → ℝ) (ε : ℝ)
    (hchange : ∀ i, success i ≤ reference i + ε)
    (hreference : ∑ i : Fin 3, reference i ≤ 1) :
    (∑ i : Fin 3, success i) / 3 ≤ 1 / 3 + ε := by
  have h := sum_le_sum (s := univ) fun i _ => hchange i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  linarith only [h, hreference]

theorem realize_species_substitution_length (r0 H duration M target : ℝ)
    (hr0 : 0 < r0) (hpositive : 0 < duration) (hduration : duration ≤ H)
    (hM : 2 * r0 * H ≤ M) (htarget : M / 2 ≤ target) :
    r0 ≤ target / duration ∧ duration * (target / duration) = target := by
  constructor
  · apply (le_div_iff₀ hpositive).mpr
    linarith only [mul_le_mul_of_nonneg_left hduration hr0.le, hM, htarget]
  · exact mul_div_cancel₀ target hpositive.ne'

end PairedMetricRooting
