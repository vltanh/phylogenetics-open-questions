import EstimatedGenes.Clocks
import EstimatedGenes.SmallBall
import EstimatedGenes.Laplace
import EstimatedGenes.Constants

namespace EstimatedGenes

/-- Lemma 6: the arbitrary (possibly biased) three-label coupling loses at most
twice its disagreement mass. No independence or error symmetry is assumed. -/
theorem arbitrary_error_margin (M : Fin 3 → Fin 3 → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (i j : Fin 3) (hij : i ≠ j) :
    trueMass M i - trueMass M j - 2 * errorMass M ≤
      estimatedMass M i - estimatedMass M j := by
  have h01 := hM 0 1
  have h02 := hM 0 2
  have h10 := hM 1 0
  have h12 := hM 1 2
  have h20 := hM 2 0
  have h21 := hM 2 1
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [trueMass, estimatedMass, errorMass] <;> linarith!

/-- The coefficient two is attained by moving η mass from label zero to label one. -/
theorem one_way_error_sharp (p₀ p₁ p₂ η : ℝ) :
    errorMass (oneWayError p₀ p₁ p₂ η) = η ∧
    estimatedMass (oneWayError p₀ p₁ p₂ η) 0 -
      estimatedMass (oneWayError p₀ p₁ p₂ η) 1 = (p₀ - p₁) - 2 * η := by
  norm_num [errorMass, estimatedMass, oneWayError]
  ring

theorem one_way_error_nonnegative (p₀ p₁ p₂ η : ℝ)
    (hη : 0 ≤ η) (hηp : η ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    ∀ i j, 0 ≤ oneWayError p₀ p₁ p₂ η i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [oneWayError] <;> linarith

/-- The gene budget in Theorem 1 guarantees η ≤ Δ/4 from the proved analytic
η ≤ K L^(-α/2) estimate; that estimate is exposed as a hypothesis here. -/
theorem gene_budget (K Δ α L η : ℝ)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hα : 0 < α) (hL : 0 < L)
    (hbudget : (4 * K / Δ) ^ (2 / α) ≤ L)
    (herror : η ≤ K / L ^ (α / 2)) :
    η ≤ Δ / 4 := by
  have hbase : 0 ≤ 4 * K / Δ := by positivity
  have hpower : (4 * K / Δ) ≤ L ^ (α / 2) := by
    have hp := Real.rpow_le_rpow
      (Real.rpow_nonneg hbase (2 / α)) hbudget (by positivity : 0 ≤ α / 2)
    rw [← Real.rpow_mul hbase] at hp
    have hexp : (2 / α) * (α / 2) = 1 := by field_simp [ne_of_gt hα]
    simpa [hexp] using hp
  have hden : 0 < L ^ (α / 2) := Real.rpow_pos_of_pos hL _
  have hnum : 4 * K ≤ L ^ (α / 2) * Δ := (div_le_iff₀ hΔ).mp hpower
  apply herror.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem estimated_margin_from_budget (Δ η margin : ℝ)
    (herror : η ≤ Δ / 4) (hmargin : Δ - 2 * η ≤ margin) :
    Δ / 2 ≤ margin := by
  linarith

/-- Final confidence implication of Theorem 1. The union/Hoeffding error bound is
explicit, not asserted as a new Lean theorem about ASTRAL's implementation. -/
theorem locus_budget (M δ m Δ error : ℝ) (hM : 0 < M) (hδ : 0 < δ)
    (hbudget : 8 * Real.log (M / δ) ≤ m * Δ ^ 2)
    (herror : error ≤ M * Real.exp (-(m * Δ ^ 2 / 8))) :
    error ≤ δ := by
  have hlog : -(m * Δ ^ 2 / 8) ≤ -Real.log (M / δ) := by linarith
  have he := Real.exp_le_exp.mpr hlog
  have hratio : 0 < M / δ := div_pos hM hδ
  have hid : M * Real.exp (-Real.log (M / δ)) = δ := by
    rw [Real.exp_neg, Real.exp_log hratio]
    field_simp [ne_of_gt hM, ne_of_gt hδ]
  calc
    error ≤ M * Real.exp (-(m * Δ ^ 2 / 8)) := herror
    _ ≤ M * Real.exp (-Real.log (M / δ)) := mul_le_mul_of_nonneg_left he hM.le
    _ = δ := hid


/-- Cap the conditional union bound before taking its mean. -/
theorem cap_union (D y : ℝ) (hd : 1 ≤ Real.log D) :
    min 1 (D * Real.exp (-y)) ≤ Real.exp 1 * Real.exp (-y / Real.log D) := by
  have hp : 0 < Real.log D := by linarith
  rw [← Real.exp_add]
  by_cases h : y ≤ Real.log D
  · refine (min_le_left _ _).trans (Real.one_le_exp_iff.mpr ?_)
    rw [neg_div]
    linarith [(div_le_one hp).mpr h]
  · apply (min_le_right _ _).trans
    by_cases hD : 0 < D
    · have he : D * Real.exp (-y) = Real.exp (Real.log D - y) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hD]
      rw [he, Real.exp_le_exp]
      have hmul : Real.log D * (Real.log D - y) ≤ Real.log D - y := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) (sub_nonpos.mpr (le_of_not_ge h))]
      rw [← sub_le_iff_le_add', le_div_iff₀ hp]
      linarith
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hD) (Real.exp_pos _).le).trans
        (Real.exp_pos _).le

/-- Survival clock lower bound for a single edge and the total time. -/
theorem edge_clock_bound (s T R W d k : ℝ)
    (hs : 0 ≤ s) (hw : 0 ≤ W) (hk : 1 ≤ k)
    (hT : T ≤ R + W) (hd : W ≤ k * d) :
    clippedClock s W * Real.exp (-s * R) ≤
      k * (min d 1 * Real.exp (-s * T)) := by
  have hk' : 0 < k := by linarith
  have h₁ : min W 1 ≤ k * min d 1 := by
    rcases le_total d 1 with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans hd
    · rw [min_eq_right h, mul_one]
      exact (min_le_right _ _).trans hk
  have h₂ : Real.exp (-s * W) * Real.exp (-s * R) ≤ Real.exp (-s * T) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hT hs]
  unfold clippedClock
  rw [mul_assoc, ← mul_assoc k]
  exact mul_le_mul h₁ h₂ (by positivity) ((le_min hw zero_le_one).trans h₁)

end EstimatedGenes
