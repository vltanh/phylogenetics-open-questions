module
public import CalibratedInduced.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CalibratedInduced
open Finset Filter
open scoped Classical

theorem exact_calibration
    {Mask Gene Edge : Type*} [Fintype Mask] [Fintype Gene] [Fintype Edge]
    (reference : Mask → ℝ) (geneLaw retention : Mask → Gene → ℝ)
    (supportMean coefficient : Mask → Gene → Edge → ℝ)
    (hpos : ∀ s g e, 0 < retention s g ∧ 0 < supportMean s g e) :
    correctedPopulation reference geneLaw retention retention supportMean supportMean coefficient =
      referencePopulation reference geneLaw coefficient := by
  unfold correctedPopulation referencePopulation
  apply sum_congr rfl
  intro s _
  apply congrArg (reference s * ·)
  apply sum_congr rfl
  intro g _
  apply congrArg (geneLaw s g * ·)
  apply sum_congr rfl
  intro e _
  obtain ⟨hr,hs⟩ := hpos s g e
  rw [div_self (mul_pos hr hs).ne', one_mul]

private lemma weighted_error {ι : Type*} [Fintype ι] (w x y z : ι → ℝ)
    (hn : ∀ i, 0 ≤ w i) (err : ∀ i, |x i - y i| ≤ z i) :
    |(∑ i, w i * x i) - ∑ i, w i * y i| ≤ ∑ i, w i * z i := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hn i)]
  exact mul_le_mul_of_nonneg_left (err i) (hn i)

theorem approximate_calibration
    {Mask Gene Edge : Type*} [Fintype Mask] [Fintype Gene] [Fintype Edge]
    (reference : Mask → ℝ) (geneLaw retention retentionFit : Mask → Gene → ℝ)
    (supportMean supportFit coefficient : Mask → Gene → Edge → ℝ)
    (bound : Mask → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (href : ∀ s, 0 ≤ reference s) (hLaw : ∀ s, isLaw (geneLaw s))
    (hratio : ∀ s g e,
      |retention s g * supportMean s g e / (retentionFit s g * supportFit s g e) - 1| ≤ η)
    (hbound : ∀ s g, (∑ e, |coefficient s g e|) ≤ bound s) :
    |correctedPopulation reference geneLaw retention retentionFit supportMean supportFit coefficient -
      referencePopulation reference geneLaw coefficient| ≤ η * ∑ s, reference s * bound s := by
  unfold correctedPopulation referencePopulation
  refine (weighted_error reference _ _ (fun s => η * bound s) href ?_).trans_eq ?_
  · intro s
    refine (weighted_error (geneLaw s) _ _ (fun _ => η * bound s) (hLaw s).1 ?_).trans_eq ?_
    · intro g
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hbound s g) hη)
      rw [mul_sum]
      apply sum_le_sum
      intro e _
      rw [← sub_one_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hratio s g e) (abs_nonneg _)
    · rw [← sum_mul, (hLaw s).2, one_mul]
  · rw [mul_sum]
    exact sum_congr rfl fun s _ => mul_left_comm _ _ _

end CalibratedInduced
