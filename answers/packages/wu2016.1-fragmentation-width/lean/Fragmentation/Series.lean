module

public import Fragmentation.Shuffle

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

private theorem shiftSum (N k : ℕ) (hk : k ≤ N) (g : ℕ → ℝ)
    (hg : ∀ j, N < k + j → g j = 0) :
    (∑ d ∈ range (N + 1), if k ≤ d then g (d - k) else 0) =
      ∑ j ∈ range (N + 1), g j := by
  conv_lhs =>
    rw [show N + 1 = k + (N + 1 - k) by omega, sum_range_add]
  have h : (∑ d ∈ range k, if k ≤ d then g (d - k) else 0) = 0 := by
    apply sum_eq_zero
    intro d hd
    simp [Nat.not_le.mpr (mem_range.mp hd)]
  rw [h, zero_add]
  simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  simp only [mem_range] at hj
  exact hg _ (by omega)

private theorem shuffle_normalized (k j : ℕ) (y : ℝ) :
    y ^ (k+j) / (k+j).factorial * ((k+j).choose k : ℝ) =
      y ^ k / k.factorial * (y ^ j / j.factorial) := by
  have hf : ((k+j).choose k : ℝ) * k.factorial * j.factorial = (k+j).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hkj : ((k+j).factorial : ℝ) ≠ 0 := by positivity
  rw [pow_add]
  field_simp
  rw [← hf]
  ring

private theorem series_cons (a : ℕ) (r : Counts) (N : ℕ) (hn : a + r.sum ≤ N)
    (y : ℝ) (f : Counts → ℝ) :
    series N y f (a :: r) =
      ∑ k ∈ range (a-1+1), y ^ k / k.factorial *
        series N y (fun s => f ((a-k) :: s)) r := by
  have single (d : ℕ) (hd : d ≤ N) :
      y ^ d / d.factorial * coarseIter d f (a :: r) =
      ∑ k ∈ range (a - 1 + 1), if k ≤ d then
        y ^ k / k.factorial * (y ^ (d-k) / (d-k).factorial *
          coarseIter (d-k) (fun s => f ((a-k) :: s)) r) else 0 := by
    rw [shuffle, mul_sum]
    let t := fun k => if k ≤ d ∧ k ≤ a-1 then
        y ^ d / d.factorial * ((d.choose k : ℝ) *
          coarseIter (d-k) (fun s => f ((a-k) :: s)) r) else 0
    trans ∑ k ∈ range (N+1), t k
    · calc
        _ = ∑ k ∈ range (d+1), t k := by
          apply sum_congr rfl
          intro k hk
          have hdk : k ≤ d := by simpa using hk
          simp [t, hdk, mul_ite]
        _ = _ := by
          apply sum_subset (range_mono (by omega))
          intro k _ hk
          have hdk : ¬ k ≤ d := by simpa using hk
          simp [t, hdk]
    · symm
      calc
        _ = ∑ k ∈ range (a-1+1), t k := by
          apply sum_congr rfl
          intro k hk
          have hka : k ≤ a-1 := by simpa using hk
          simp only [t, hka, and_true]
          split
          · rename_i hkd
            have h := shuffle_normalized k (d-k) y
            rw [Nat.add_sub_of_le hkd] at h
            rw [← mul_assoc, ← mul_assoc, h]
          · rfl
        _ = _ := by
          apply sum_subset (range_mono (by omega))
          intro k _ hk
          have hka : ¬ k ≤ a-1 := by simpa using hk
          simp [t, hka]
  unfold series
  rw [sum_congr rfl (fun d hd => single d (by simpa using hd)), sum_comm]
  apply sum_congr rfl
  intro k hk
  have hka : k ≤ a - 1 := by simpa using hk
  rw [mul_sum]
  apply shiftSum N k (by omega) (fun j => y ^ k / k.factorial *
    (y ^ j / j.factorial * coarseIter j (fun s => f ((a-k) :: s)) r))
  intro j hj
  rw [exhausted _ (by omega : r.sum < j), mul_zero, mul_zero]

/-- `lemma:series` The exponential generating function separates over coordinates. -/
theorem tagged_series (N : ℕ) (x y : ℝ) (f : Counts → ℝ) (r : Counts)
    (hr : r.sum ≤ N) : tagged x y r f = x ^ r.sum * series N y f r := by
  induction r generalizing f with
  | nil =>
      rw [series, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
      · simp [tagged, coarseIter]
      · intro d _ hd
        rw [exhausted _ (show ([] : Counts).sum < d from Nat.pos_of_ne_zero hd), mul_zero]
  | cons a r ih =>
      rw [List.sum_cons] at hr
      rw [tagged, oneTag, List.sum_cons, pow_add, series_cons _ _ _ hr, mul_assoc]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [ih _ (by omega)]
      ring

end Fragmentation
