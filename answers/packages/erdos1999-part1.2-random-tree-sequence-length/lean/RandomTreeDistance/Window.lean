module
public import RandomTreeDistance.Accuracy
public import RandomTreeDistance.Reverse
public import RandomTreeDistance.Profile
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

private lemma window_tail (k : ℕ) (a b p h d : ℝ) (hk : 0 < k)
    (ha : 0 < a) (hb : a ≤ b) (hp : 0 < p) :
    pairTail k b d ≤ Real.exp (2 * p * (d - 2*h)) *
      Real.exp (p * (Real.log (2048 * p / (min 1 a)^2) - (Real.log k - 4*h))) := by
  have kp : 0 < (k:ℝ) := by positivity
  have ap : 0 < min 1 a := lt_min one_pos ha
  have mono : (min 1 a)^2 ≤ (min 1 b)^2 := by gcongr
  let x := (k:ℝ) * (min 1 a)^2 * Real.exp (-2*d) / 2048
  have xp : 0 < x := by unfold x; positivity
  have bound : p * Real.log (x/p) ≤ x := by
    have l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos xp hp)) hp.le
    rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at l
    linarith
  have eq : Real.log (x/p) = Real.log k - 2*d - Real.log (2048 * p / (min 1 a)^2) := by
    rw [Real.log_div xp.ne' hp.ne']
    unfold x
    rw [Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul kp.ne' (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) hp.ne']
    ring
  rw [eq] at bound
  unfold pairTail
  rw [← Real.exp_add, Real.exp_le_exp]
  refine le_trans (b := -x) ?_ (by linarith only [bound])
  unfold x
  rw [← neg_div, ← neg_mul, ← neg_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left mono (neg_nonpos.mpr kp.le)) (Real.exp_pos _).le) (by norm_num)

theorem windowFloor {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a b p h C : ℝ) (hk : 0 < k)
    (ha : 0 < a) (hb : a ≤ b) (hp : 0 < p) (hw : regularWindow T p h C) :
    1 - C * Real.exp (p * (Real.log (2048 * p / (min 1 a)^2) -
      (Real.log k - 4*h))) ≤ T.accuracyFloor k b := by
  unfold WeightedTree.accuracyFloor
  apply sub_le_sub_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw.2 (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ => window_tail k a b p h (T.distance i j) hk ha hb hp

theorem windowRecovery {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a b p h C : ℝ) (hk : 0 < k)
    (ha : 0 < a) (hb : a ≤ b) (hp : 0 < p) (hw : regularWindow T p h C) :
    1 - C * Real.exp (p * (Real.log (2048 * p / (min 1 a)^2) -
      (Real.log k - 4*h))) ≤ T.goodMatrixProbability k b := by
  exact (windowFloor T k a b p h C hk ha hb hp hw).trans (pathAccuracy T k b hk (ha.trans_le hb))

theorem windowObstruction {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : WeightedTree V) (k : ℕ) (h C L : ℝ) (hk : 0 < k)
    (hD : 2 * h - C ≤ T.diameter) (hh : 1 ≤ 2*h - C)
    (hL : Real.log k - 4*h ≤ L) :
    T.allFiniteProbability k ≤ 1 - Real.exp (-2 * Real.exp (L + 2*C)) / 4 := by
  obtain ⟨i,j,diam⟩ := T.diam_attained
  have large : 1 ≤ T.distance i j := diam.symm ▸ hh.trans hD
  have ne : i ≠ j := by
    intro eq
    rw [eq,T.dist_self] at large
    norm_num at large
  have small : Real.exp (-T.distance i j) ^ 2 ≤ 1/2 := by
    rw [sq, ← Real.exp_add, ← neg_add, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [large,Real.add_one_le_exp (T.distance i j + T.distance i j)]
  refine (diameterObstruction T i j k ne hk small).trans ?_
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Real.exp_le_exp, mul_assoc]
  apply mul_le_mul_of_nonpos_left _ (by norm_num)
  rw [← Real.exp_log (by positivity : 0 < (k:ℝ)), sq, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  linarith only [hD,diam,hL]

end RandomTreeDistance
