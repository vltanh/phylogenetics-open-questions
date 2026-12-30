module
public import LocationMetric.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open scoped ENNReal NNReal
variable {α : Type} [DecidableEq α]

namespace Waiting

open Finset

variable {k : ℕ}

lemma covariance (u f g : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i)
    (ordered : ∀ i j, 0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i, u i * f i) * (∑ i, u i * g i) ≤
      (∑ i, u i * (f i * g i)) * (∑ i, u i) := by
  have h :
      (∑ i, u i * f i) * (∑ i, u i * g i) + (∑ i, u i * g i) * (∑ i, u i * f i) ≤
      (∑ i, u i * (f i * g i)) * (∑ i, u i) + (∑ i, u i) * (∑ i, u i * (f i * g i)) := by
    simp only [sum_mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (mul_nonneg (hu i) (hu j)) (ordered i j)]
  linarith only [h]

lemma moment (u b : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, 0 ≤ b i)
    (mass : (∑ i, u i) ≤ 1) (m n : ℕ) :
    (∑ i, u i * b i ^ m) * (∑ i, u i * b i ^ n) ≤ ∑ i, u i * b i ^ (m+n) := by
  have h := covariance u (fun i => b i ^ m) (fun i => b i ^ n) hu
  simp only [pow_add]
  refine (h ?_).trans (mul_le_of_le_one_right ?_ mass)
  · intro i j
    rcases le_total (b i) (b j) with le | le
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (hb i) le _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (hb i) le _))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hb j) le _))
        (sub_nonneg.mpr (pow_le_pow_left₀ (hb j) le _))
  · exact sum_nonneg fun i _ =>
      mul_nonneg (hu i) (mul_nonneg (pow_nonneg (hb i) m) (pow_nonneg (hb i) n))

lemma shifted (w p : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) = 1) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (half : ∀ i, p i ≤ 1 / 2) (a b : ℕ) :
    geometricMass w p a * geometricMass w p b ≤ geometricMass w p (a+b+1) := by
  let u := fun i => w i * p i / (1 - p i)
  have pos (i) : 0 < 1 - p i := sub_pos.mpr (hp i).2
  have nonneg (i) : 0 ≤ u i := div_nonneg (mul_nonneg (hw i) (hp i).1.le) (pos i).le
  have bound : (∑ i, u i) ≤ 1 := by
    apply le_trans _ hsum.le
    exact sum_le_sum fun i _ => (div_le_iff₀ (pos i)).mpr
      (mul_le_mul_of_nonneg_left (by linarith [half i]) (hw i))
  have identity (r : ℕ) :
      geometricMass w p r = ∑ i, u i * (1 - p i) ^ (r+1) := by
    refine sum_congr rfl fun i _ => ?_
    unfold u
    rw [pow_succ, mul_comm ((1-p i)^r), ← mul_assoc, div_mul_cancel₀ _ (pos i).ne']
  rw [identity, identity, identity, show a+b+1+1 = a+1+(b+1) by omega]
  exact moment u (fun i => 1-p i) nonneg (fun i => (pos i).le) bound _ _

end Waiting

/-- Corollary 2, including the shifted inequality for the restricted mixture. -/
theorem geometric_spacing {k : ℕ} (w p : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin k, w i) = 1)
    (hp : ∀ i, 0 < p i ∧ p i < 1) :
    Monotone (geometricSpacing w p) ∧
      ((∀ i, p i ≤ 1 / 2) → ShiftedSubadditive (geometricSpacing w p)) := by
  have pos (r : ℕ) : 0 < geometricMass w p r := by
    obtain ⟨i, hi, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ one_ne_zero :
      (∑ j, w j) ≠ 0)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (mul_nonneg (hw j) (hp j).1.le)
      (pow_nonneg (sub_nonneg.mpr (hp j).2.le) _))
      ⟨i,hi,mul_pos (mul_pos (lt_of_le_of_ne (hw i) (Ne.symm ne)) (hp i).1)
        (pow_pos (sub_pos.mpr (hp i).2) _)⟩
  constructor
  · intro a b le
    apply Real.toNNReal_mono
    apply neg_le_neg
    apply Real.log_le_log (pos b)
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr (hp i).2.le)
        (sub_le_self _ (hp i).1.le) le) (mul_nonneg (hw i) (hp i).1.le)
  · intro half a b
    have h := Real.log_le_log (mul_pos (pos a) (pos b)) (Waiting.shifted w p hw hsum hp half a b)
    rw [Real.log_mul (pos a).ne' (pos b).ne'] at h
    exact (Real.toNNReal_mono ((neg_le_neg h).trans_eq (neg_add _ _))).trans
      Real.toNNReal_add_le

end LocationMetric
