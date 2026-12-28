module
public import CompleteMDC.Shape
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

theorem triangular (D : Finset ℕ) :
    2 * (∑ i ∈ D, ∑ j ∈ D, if i ≤ j then (1:ℝ) else 0) =
      D.card * ((D.card:ℝ)+1) := by
  let f := fun i j : ℕ => if i ≤ j then (1:ℝ) else 0
  have e (i j : ℕ) : f i j + f j i = 1 + (if j = i then 1 else 0) := by
    rcases lt_trichotomy i j with lt|eq|gt
    · simp [f,lt.le,not_le.mpr lt,lt.ne']
    · simp [f,eq]
    simp [f,gt.le,not_le.mpr gt,gt.ne]
  have u : (∑ i ∈ D, ∑ j ∈ D, f i j) = ∑ i ∈ D, ∑ j ∈ D, f j i := sum_comm
  change 2 * (∑ i ∈ D, ∑ j ∈ D, f i j) = _
  rw [two_mul]
  conv_lhs => rhs; rw [u]
  simp only [← sum_add_distrib,e]
  simp [sum_add_distrib]
  ring

theorem rotation (D : Finset ℕ) (T : ℕ) (fail : D.card < T)
    (runs : ℕ → ℝ)
    (ends : ∀ i ∈ D, runs i ≤ ∑ j ∈ D, if i ≤ j then (1:ℝ) else 0) :
    (∑ i ∈ D, runs i) / T ≤ (D.card:ℝ)/2 := by
  have a : (D.card:ℝ)+1 ≤ T := by exact_mod_cast fail
  have b : 0 < (T:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) D.card]
  rw [div_le_iff₀ b]
  linarith only [triangular D,sum_le_sum ends,
    mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) D.card)]

theorem draw (m r i : ℝ) (hm : 0 < m) (hi : 0 ≤ i) (bound : i < m) (le : r ≤ m)
    (hr : 0 ≤ r) : 0 ≤ max (r-i) 0/(m-i) ∧ max (r-i) 0/(m-i) ≤ r/m := by
  have mp := sub_pos.mpr bound
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ mp hm]
  rcases le_total i r with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith
  rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
  positivity

theorem sample (m r x : ℝ) (hm : 5 ≤ m) (hr : 0 ≤ r) (hx : r/m ≤ x)
    (hi : x ≤ 1) :
    (∏ i ∈ range 5, max (r-i) 0/(m-i)) ≤ x^5 := by
  have p : 0 < m := by linarith
  have lt : r ≤ m := (div_le_one p).mp (hx.trans hi)
  have a (i : ℕ) (h : i ∈ range 5) := draw m r i p (by positivity)
    (lt_of_lt_of_le (show (i:ℝ) < 5 by exact_mod_cast mem_range.mp h) hm) lt hr
  apply le_trans (b := ∏ _i ∈ range 5, x)
  · exact Finset.prod_le_prod₀ (fun i h => (a i h).1) fun i h => (a i h).2.trans hx
  simp

end CompleteMDC
