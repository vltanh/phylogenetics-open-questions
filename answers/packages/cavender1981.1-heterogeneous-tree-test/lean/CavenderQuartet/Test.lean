module
public import CavenderQuartet.Concentration
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical


lemma radius_sq {n : ℕ} {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    radius n a ^ 2 = Real.log (14 / a) / (2 * n) := by
  have : 0 < Real.log (14 / a) :=
    Real.log_pos ((one_lt_div ha.1).mpr (by linarith [ha.2]))
  exact Real.sq_sqrt (by positivity)

lemma score_failure {n : ℕ} (hn : 0 < n) {L : Fin n → Law} (hL : ∀ k, isLaw (L k))
    {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (bad : (Fin n → Pattern) → Prop)
    (hbad : ∀ x, bad x → 4 * radius n a < |score (empiricalMoments x) - score (averageMoments L)|) :
    sampleRisk L bad ≤ a := by
  let r := radius n a
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have ha0 := ha.1
  have hcal : Real.exp (-(n:ℝ)*(2*r)^2 / 2) = a/14 := by
    rw [mul_pow,show r^2 = _ from radius_sq (n:=n) ha]
    have key : -(n:ℝ)*(2^2*(Real.log (14 / a)/(2*n)))/2 = -Real.log (14 / a) := by
      field_simp
    rw [key,Real.exp_neg,Real.exp_log (by positivity),inv_div]
  calc
    _ ≤ ∑ x, ∑ i, (expo L i (2*r) x + expo L i (-(2*r)) x) := by
      apply sum_le_sum
      intro x _
      have pos (i : Fin 7) (_ : i ∈ univ) :=
        add_nonneg (expo_pos hL i (2*r) x) (expo_pos hL i (-(2*r)) x)
      split
      next hx =>
        have he : ∃ i, 2*r < |empiricalMoments x i - averageMoments L i| := by
          by_contra! no
          exact (not_lt.mpr (score_error _ _ r no)) (hbad x hx)
        obtain ⟨i,hi⟩ := he
        refine le_trans ?_ (single_le_sum pos (mem_univ i))
        rcases lt_abs.mp hi with h|h
        · exact le_add_of_le_of_nonneg (expo_ge hn hL _ _ _ (by nlinarith)) (expo_pos hL _ _ _)
        · exact le_add_of_nonneg_of_le (expo_pos hL _ _ _) (expo_ge hn hL _ _ _ (by nlinarith))
      next => exact sum_nonneg pos
    _ ≤ ∑ _i : Fin 7, (a/14 + a/14) := by
      rw [Finset.sum_comm]
      apply sum_le_sum
      intro i _
      rw [Finset.sum_add_distrib]
      apply add_le_add
      · exact (expo_sum hL i _).trans hcal.le
      · exact (expo_sum hL i _).trans (by rw [neg_sq,hcal])
    _ = a := by simp; ring

theorem finite_test {n : ℕ} (hn : 0 < n) (L : Fin n → Law) (hL : ∀ k, isLaw (L k))
    (alpha : ℝ) (ha : alpha ∈ Set.Ioo (0 : ℝ) 1) :
    ((∃ s, ∀ k, respectsSplit s (moments (L k))) →
      sampleRisk L (fun x => 4 * radius n alpha < score (empiricalMoments x)) ≤ alpha) ∧
    (0 < score (averageMoments L) →
      (32 * Real.log (14 / alpha) / (score (averageMoments L)) ^ 2 < (n : ℝ)) →
      sampleRisk L (fun x => score (empiricalMoments x) ≤ 4 * radius n alpha) ≤ alpha) := by
  constructor
  · rintro ⟨s,h⟩
    apply score_failure hn hL ha
    intro x hx
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith [average_null hn.ne' s L h]
  · intro pos enough
    rw [div_lt_iff₀ (by positivity)] at enough
    have strong : 8 * radius n alpha < score (averageMoments L) := by
      have h : (8 * radius n alpha)^2 < score (averageMoments L)^2 := by
        rw [mul_pow, radius_sq ha, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        linarith
      nlinarith
    apply score_failure hn hL ha
    intro x hx
    apply lt_of_lt_of_le _ (neg_le_abs _)
    linarith

end CavenderQuartet
