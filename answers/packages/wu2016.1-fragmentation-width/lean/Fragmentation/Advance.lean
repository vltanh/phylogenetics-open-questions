module

public import Fragmentation.Fuse
public import Fragmentation.Moments

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

theorem tensor_tagged (L : Axes) (x y : ℝ) (f : Counts → ℝ) :
    tensor (L.map (fun A => A.step x y)) f = tensor L (fun r => tagged x y r f) := by
  induction L generalizing f with
  | nil => rfl
  | cons A L ih =>
      simp only [List.map_cons, tensor, read_step, ih, tagged, oneTag, tensor_scale, tensor_total]

theorem sumR_toList {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    sumR s.toList f = ∑ i ∈ s, f i := by
  unfold sumR
  rw [← List.sum_toFinset _ s.nodup_toList, toList_toFinset]

theorem grid_transfer (N : ℕ) (c : ℕ → ℕ → ℝ) (L : Axes)
    (h : capacity L ≤ N) (f : Counts → ℝ) :
    mass (gridRows N c L) f = tensor L (coarseBranch N (fun r => c r.sum) f) := by
  simp only [mass, gridRows, sumR_flatMap, sumR_map, sumR_toList, tensor_tagged]
  simp only [← tensor_scale, ← tensor_total]
  apply tensor_bound
  intro r hr
  exact (branch_separation N c f r (hr.trans h)).symm

theorem extend_branch {n N : ℕ} (hn : n ≤ N) (c : ℕ → ℕ → ℝ) (f : Counts → ℝ) :
    coarseBranch N (fun r d => if d ≤ n then c r.sum d else 0) f =
      coarseBranch n (fun r => c r.sum) f := by
  funext r
  unfold coarseBranch
  symm
  calc
    _ = ∑ d ∈ range (n+1), (if d ≤ n then c r.sum d else 0) * coarseIter d f r := by
      apply sum_congr rfl
      intro d hd
      simp [show d ≤ n by simpa using hd]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro d _ hd
      simp [show ¬d ≤ n by simpa using hd]

/-- `prop:mixture` Summing the tagged rows realizes a finite branch. -/
theorem mass_advance (n : ℕ) (c : ℕ → ℕ → ℝ) (M : Mixture) (f : Counts → ℝ) :
    mass (advance n c M) f = mass M (coarseBranch n (fun r => c r.sum) f) := by
  simp only [advance, mass, sumR_flatMap, sumR_map, mul_assoc, sumR_mul_left]
  apply sumR_congr
  intro z _
  rw [← extend_branch (le_max_left n (capacity z.2)) c f]
  rw [← grid_transfer _ (fun a d => if d ≤ n then c a d else 0) _ (le_max_right _ _)]
  rfl

end Fragmentation
