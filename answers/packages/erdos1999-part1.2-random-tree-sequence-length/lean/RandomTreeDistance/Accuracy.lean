module
public import RandomTreeDistance.Moments
public import RandomTreeDistance.Deviation
public import RandomTreeDistance.Profile
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

private lemma pair_penalty {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a : ℝ) (hk : 0 < k) (ha : 0 < a)
    (i j : V) (σ : ℝ) (hs : |σ| = 1) :
    let r := Real.exp (-T.distance i j)
    let δ := min 1 a * r / 20
    avg (iid T.siteMass k) (fun ω =>
      Real.exp ((k:ℝ) * (δ/2 * (σ * (T.correlation ω i j - r)) - δ^2/2))) ≤
      pairTail k a (T.distance i j) := by
  intro r δ
  have rp : 0 < r := Real.exp_pos _
  have ru : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (T.dist_nonneg i j))
  have du : δ ≤ 1 := by
    unfold δ
    linarith only [mul_le_of_le_one_left rp.le (min_le_left 1 a),ru]
  refine (signed_deviation T.siteMass (fun ω => T.pairSign ω i j) T.site_law
    (fun ω => T.pair_unit ω i j) r (T.pair_mean i j) (by rwa [abs_of_pos rp]) δ σ
    (by unfold δ; positivity) du hs k hk).trans ?_
  unfold pairTail
  apply Real.exp_le_exp.mpr
  have rr : Real.exp (-2*T.distance i j) = r^2 := by
    unfold r
    rw [sq,← Real.exp_add]
    congr 1
    ring
  rw [rr]
  unfold δ
  linarith only [show 0 ≤ (k:ℝ) * (min 1 a)^2 * r^2 by positivity]

private lemma penalty_small (k : ℕ) (hk : 0 < k) (δ x : ℝ) (hd : 0 < δ)
    (h : Real.exp ((k:ℝ) * (δ/2 * x - δ^2/2)) < 1) : x ≤ δ := by
  have kp : (0:ℝ) < k := by positivity
  rw [Real.exp_lt_one_iff] at h
  by_contra! gt
  have big : 0 ≤ δ/2*x - δ^2/2 := by
    linarith only [mul_lt_mul_of_pos_left gt hd]
  exact (not_lt_of_ge (mul_nonneg kp.le big)) h

theorem pathAccuracy {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a : ℝ) (hk : 0 < k) (ha : 0 < a) :
    1 - ∑ i : V, ∑ j : V, pairTail k a (T.distance i j) ≤ T.goodMatrixProbability k a := by
  let r (i j : V) := Real.exp (-T.distance i j)
  let δ (i j : V) := min 1 a * r i j / 20
  let e := Fintype.equivFin V
  let σ (i j : V) : ℝ := if e i < e j then 1 else -1
  let P (ω : Fin k → T.EdgeSigns) (i j : V) :=
    Real.exp ((k:ℝ) * (δ i j/2 * (σ i j * (T.correlation ω i j - r i j)) - (δ i j)^2/2))
  let total := fun ω => ∑ i, ∑ j, P ω i j
  have nn (ω i j) : 0 ≤ P ω i j := (Real.exp_pos _).le
  have small (ω) (ht : total ω < 1) (i j : V) :
      σ i j * (T.correlation ω i j - r i j) ≤ δ i j := by
    apply penalty_small k hk _ _ (by unfold δ r; positivity)
    have h : P ω i j ≤ ∑ y, P ω i y := single_le_sum (fun y _ => nn ω i y) (mem_univ j)
    exact (h.trans (single_le_sum (f := fun x => ∑ y, P ω x y)
      (fun _ _ => sum_nonneg fun _ _ => nn _ _ _) (mem_univ i))).trans_lt ht
  have ok (ω) (ht : total ω < 1) (i j : V) (ne : i ≠ j) :
      0 < T.correlation ω i j ∧ |-Real.log (T.correlation ω i j) - T.distance i j| ≤ a / 16 := by
    apply log_accuracy _ _ _ ha
    have rev : T.distance j i = T.distance i j := by
      unfold WeightedTree.distance
      exact sum_congr rfl fun S _ => by simp only [iff_comm (a := j ∈ S)]
    have corr : T.correlation ω j i = T.correlation ω i j := by
      unfold WeightedTree.correlation
      congr 1
      refine sum_congr rfl fun t _ => ?_
      unfold WeightedTree.pairSign
      exact prod_congr rfl fun S _ => by simp only [iff_comm (a := j ∈ S.val)]
    have front := small ω ht i j
    have back := small ω ht j i
    unfold σ δ r at front back
    rw [rev,corr] at back
    rw [abs_le]
    rcases lt_or_gt_of_ne (e.injective.ne ne) with lt | gt
    · rw [ite_eq_left lt, one_mul] at front
      rw [ite_eq_right (not_lt_of_ge lt.le), neg_one_mul] at back
      exact ⟨neg_le.mp back, front⟩
    · rw [ite_eq_right (not_lt_of_ge gt.le), neg_one_mul] at front
      rw [ite_eq_left gt, one_mul] at back
      exact ⟨neg_le.mp front, back⟩
  have bounds : avg (iid T.siteMass k) total ≤
      ∑ i, ∑ j, pairTail k a (T.distance i j) := by
    unfold total
    rw [avg_sum]
    refine sum_le_sum fun i _ => ?_
    rw [avg_sum]
    refine sum_le_sum fun j _ => pair_penalty T k a hk ha i j (σ i j) ?_
    unfold σ
    split <;> simp
  have prob := T.site_law.iid_law k
  refine (sub_le_sub_left bounds 1).trans ?_
  rw [← prob.const 1, ← avg_sub]
  unfold avg WeightedTree.goodMatrixProbability WeightedTree.sampleProbability
  rw [sum_filter]
  refine sum_le_sum fun ω _ => ?_
  split
  · exact mul_le_of_le_one_right (prob.1 ω)
      (sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _))
  · rename_i bad
    exact mul_nonpos_of_nonneg_of_nonpos (prob.1 ω)
      (sub_nonpos.mpr (le_of_not_gt fun h => bad (ok ω h)))

theorem dominatedAccuracy {V : Type} [Fintype V] [DecidableEq V]
    (T U : WeightedTree V) (k : ℕ) (a : ℝ) (hk : 0 < k) (ha : 0 < a)
    (h : ∀ i j, U.distance i j ≤ T.distance i j) :
    T.accuracyFloor k a ≤ U.goodMatrixProbability k a := by
  refine le_trans ?_ (pathAccuracy U k a hk ha)
  apply sub_le_sub_left
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg k)) (sq_nonneg _))
  exact Real.exp_le_exp.mpr (by linarith only [h i j])

theorem diameterFloor {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a : ℝ) :
    1 - recoveryFailureBound (Fintype.card V) k a T.diameter ≤ T.accuracyFloor k a := by
  unfold WeightedTree.accuracyFloor
  apply sub_le_sub_left
  calc
    _ ≤ ∑ _i : V, ∑ _j : V, pairTail k a T.diameter := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg k)) (sq_nonneg _))
      exact Real.exp_le_exp.mpr (by linarith only [T.dist_le i j])
    _ = _ := by
      rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
      unfold pairTail recoveryFailureBound
      ring

theorem weightedAccuracy {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a : ℝ) (hn : 4 ≤ Fintype.card V) (hk : 0 < k) (ha : 0 < a)
    (hbound : ∀ S ∈ T.splits, a ≤ T.length S) :
    1 - recoveryFailureBound (Fintype.card V) k a T.diameter ≤ T.goodMatrixProbability k a := by
  let _ := hn
  let _ := hbound
  exact (diameterFloor T k a).trans (pathAccuracy T k a hk ha)

end RandomTreeDistance
