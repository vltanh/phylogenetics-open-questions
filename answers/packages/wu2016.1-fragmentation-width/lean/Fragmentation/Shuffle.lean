module

public import Fragmentation.Main
public import Fragmentation.KernelDefs

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

theorem sumR_sum {α ι : Type*} (xs : List α) (s : Finset ι) (f : α → ι → ℝ) :
    sumR xs (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, sumR xs (fun a => f a i) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, sum_add_distrib]

theorem sumR_zero {α : Type*} (xs : List α) : sumR xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all

theorem sum_nextCounts {r s : Counts} (h : s ∈ nextCounts r) : s.sum + 1 = r.sum := by
  induction r generalizing s with
  | nil => simp [nextCounts] at h
  | cons a r ih =>
      rw [nextCounts] at h
      rcases List.mem_append.mp h with ha | hb
      · split at ha
        · simp only [List.mem_singleton] at ha
          subst s
          simp only [List.sum_cons]
          omega
        · simp at ha
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
        have := ih ht
        simp only [List.sum_cons]
        omega

theorem exhausted {d : ℕ} {r : Counts} (f : Counts → ℝ) (h : r.sum < d) :
    coarseIter d f r = 0 := by
  induction d generalizing r with
  | zero => omega
  | succ d ih =>
      rw [coarseIter, coarseStep, ← sumR_zero (nextCounts r)]
      apply sumR_congr
      intro s hs
      have := sum_nextCounts hs
      exact ih (by omega)

/-- `lemma:shuffle` Split ordered decrements between a head coordinate and the tail. -/
theorem shuffle (d a : ℕ) (r : Counts) (f : Counts → ℝ) :
    coarseIter d f (a :: r) =
      ∑ k ∈ range (d + 1), if k ≤ a - 1 then
        (d.choose k : ℝ) * coarseIter (d - k) (fun s => f ((a - k) :: s)) r else 0 := by
  induction d generalizing a r with
  | zero => simp [coarseIter]
  | succ d ih =>
      have tail :
          sumR (nextCounts r) (fun s => coarseIter d f (a :: s)) =
          ∑ k ∈ range (d + 1), if k ≤ a - 1 then
            (d.choose k : ℝ) * coarseIter (d - k + 1) (fun s => f ((a - k) :: s)) r
            else 0 := by
        simp_rw [ih a]
        rw [sumR_sum]
        apply sum_congr rfl
        intro k _
        split <;> simp [*, coarseIter, coarseStep, sumR_zero]
      have head :
          sumR (if 1 < a then [(a - 1) :: r] else []) (coarseIter d f) =
          ∑ k ∈ range (d + 1), if k + 1 ≤ a - 1 then
            (d.choose k : ℝ) * coarseIter (d - k) (fun s => f ((a - (k+1)) :: s)) r
            else 0 := by
        split
        · simp only [sumR_cons, sumR_nil, add_zero, ih]
          apply sum_congr rfl
          intro k _
          rw [show a - 1 - k = a - (k+1) by omega]
          split_ifs <;> first | rfl | omega
        · rw [sumR_nil]
          symm
          apply sum_eq_zero
          intro k _
          split <;> first | rfl | omega
      rw [coarseIter, coarseStep, nextCounts, sumR_append, sumR_map, head, tail]
      rw [sum_range_succ' (fun k => if k ≤ a - 1 then
          ((d+1).choose k : ℝ) * coarseIter (d+1-k) (fun s => f ((a-k) :: s)) r else 0)]
      have extend : ∀ g : ℕ → ℝ, g (d + 1) = 0 →
          (∑ k ∈ range (d+1), g k) = (∑ k ∈ range (d+1), g (k+1)) + g 0 := by
        intro g hg
        rw [← sum_range_succ', sum_range_succ g (d+1), hg, add_zero]
      rw [extend (fun k => if k ≤ a - 1 then
          (d.choose k : ℝ) * coarseIter (d-k+1) (fun s => f ((a-k) :: s)) r else 0)
          (by simp)]
      simp only [Nat.zero_le, ite_true, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul]
      rw [← add_assoc, ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, add_mul]
      split
      · by_cases h : k < d
        · rw [show d - (k + 1) + 1 = d - k by omega]
        · have h' : k = d := by omega
          subst k
          simp
      · simp_all

end Fragmentation
