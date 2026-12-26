module
public import SkeletonLaw.Truncate
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

theorem transform (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window)
    (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) (p : 0 ≤ B) (q : B ≤ A)
    (eq : bridge P V a) (bounds : controls P W A B)
    (v : ℝ) (hv : 0 ≤ v) (hi : v ≤ 1) :
    Tendsto (fun n => series (normalized V a n) (n-1) v) atTop (𝓝 (mg A B v)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  have g : 0 ≤ penalty v A B := sub_nonneg.mpr ((mul_le_of_le_one_left p hi).trans q)
  filter_upwards [bounds v hv hi (ε/5) (by positivity), eventually_ge_atTop 2] with n h hn
  rw [Real.dist_eq,eq n hn v hv hi]
  exact (transfer _ _ _ _ _ hv hi g (by positivity) h).trans_lt (by linarith)

theorem recovery (w : ℕ → ℝ) (m k : ℕ) (v : ℝ) (lv : 0 < v) (hv : v ≤ 1)
    (pos : ∀ i ≤ m, 0 ≤ w i) (fit : k ≤ m) :
    |(series w m v - ∑ i ∈ range k, w i * v^i) / v^k - w k| ≤ v * series w m 1 := by
  have sub : range (k+1) ⊆ range (m+1) := range_mono (by omega)
  let D := range (m+1) \ range (k+1)
  have h (i : ℕ) (hi : i ∈ D) : i ≤ m ∧ k+1 ≤ i := by
    exact ⟨Nat.le_of_lt_succ (mem_range.mp (Finset.mem_sdiff.mp hi).1),
      le_of_not_gt (fun e => (Finset.mem_sdiff.mp hi).2 (mem_range.mpr e))⟩
  have a : (series w m v - ∑ i ∈ range k, w i * v^i) / v^k - w k =
      (∑ i ∈ D, w i * v^i) / v^k := by
    rw [div_sub' (by positivity : v^k ≠ 0)]
    unfold series
    unfold D
    rw [sum_sdiff_eq_sub sub,sum_range_succ _ k]
    ring
  rw [a,abs_of_nonneg (div_nonneg
    (sum_nonneg fun i hi => mul_nonneg (pos i (h i hi).1) (by positivity)) (by positivity)),
    div_le_iff₀ (by positivity)]
  have b : (∑ i ∈ D, w i * v^i) ≤ ∑ i ∈ D, w i * v^(k+1) := by
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one lv.le hv (h i hi).2) (pos i (h i hi).1)
  rw [← sum_mul] at b
  have c : ∑ i ∈ D, w i ≤ series w m 1 := by
    simp only [series,one_pow,mul_one]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun i hi _ =>
      pos i (Nat.le_of_lt_succ (mem_range.mp hi))
  apply b.trans
  rw [pow_succ,← mul_assoc,mul_comm _ v]
  nlinarith [mul_le_mul_of_nonneg_right c (show 0 ≤ v^k*v by positivity)]

theorem targetBound (A B v : ℝ) (k : ℕ) (hB : 0 ≤ B) (lv : 0 < v) (hi : B*v ≤ 1) :
    |(mg A B v - ∑ i ∈ range k, target A B i * v^i) / v^k - target A B k| ≤
      (exp (-A) * B^(k+1) * ((k+1).succ / (((k+1).factorial:ℝ) * (k+1:ℕ)))) * v := by
  have e : mg A B v = exp (-A) * exp (B*v) := by
    unfold mg penalty
    rw [← exp_add]
    congr 1
    ring
  have l (n : ℕ) : ∑ i ∈ range n, target A B i * v^i =
      exp (-A) * ∑ i ∈ range n, (B*v)^i / i.factorial := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_pow,target]
    ring
  have t := Real.exp_bound (x:=B*v) (by rw [abs_of_nonneg (by positivity)]; exact hi)
    (Nat.succ_pos k)
  rw [abs_of_nonneg (by positivity : 0 ≤ B*v),mul_pow] at t
  rw [div_sub' (by positivity : v^k ≠ 0),sub_sub,mul_comm (v^k),
    ← sum_range_succ (fun i => target A B i * v^i), l,e,
    ← mul_sub,abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by positivity : 0 < v^k),
    div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left t (exp_pos _).le)
  apply le_of_eq
  simp only [Nat.succ_eq_add_one]
  ring

end SkeletonLaw
