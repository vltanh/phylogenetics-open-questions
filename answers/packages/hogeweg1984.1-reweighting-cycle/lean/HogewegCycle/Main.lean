module
public import HogewegCycle.Updates
public import HogewegCycle.Checked
public import HogewegCycle.Prune
public import HogewegCycle.Weighted
public import HogewegCycle.Guard
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HogewegCycle
open Finset
open scoped Classical

set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

theorem no_unrooted_fixed_point : ¬ Run 5 [] (singles 8) := by
  intro h
  exact Bool.noConfusion (blocks.symm.trans (keepRun h))

theorem distinctSplits :
    showsSide 8 96 (sides bPath) = true ∧ showsSide 8 96 (sides aPath) = false := by
  decide +kernel

theorem table :
    (List.range 25).all (fun g => strictAt g (singles 5) (nextPlan g)) = true := by
  decide +kernel

theorem mismatch : (guides 4).all allOutcomes = true := by
  decide +kernel

theorem unweighted :
    strictAt 25 (singles 5) abD = true ∧
    (progress dGuide).map (fun u => u.2.1) = [19] ∧
    strictAt 19 (singles 5) abC = true ∧
    (progress cGuide).map (fun u => u.2.1) = [5] ∧
    strictAt 5 (singles 5) abD = true ∧
    differs dGuide abC = true ∧ differs cGuide abD = true := by
  decide +kernel

theorem noUnweighted (t : Guide) (ht : t ∈ guides 4) :
    (progress t) ≠ [] ∧ ∀ r ∈ progress t,
      r.2.2 = true ∧ strictAt r.2.1 (singles 5) (nextPlan r.2.1) = true ∧
      differs t (nextPlan r.2.1) = true := by
  have h := List.all_eq_true.mp mismatch t ht
  simp only [allOutcomes,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,fun r hr => ?_⟩
  obtain ⟨lt,ne⟩ := h.2 r hr
  have a : accepted t = true := List.all_eq_true.mp allOptimal _ ht
  exact ⟨List.all_eq_true.mp a _ hr,List.all_eq_true.mp table _ (List.mem_range.mpr lt),ne⟩

theorem gapMargin {x y r z : ℝ} (openCost : 14/3 < x) (ext : 0 ≤ y)
    (raw : z ≤ if r = 2 then 9 else 14)
    (discrete : r = 2 ∨ 3 ≤ r) :
    z < r*x ∧ z - 5 < (r-1)*(x+y) := by
  rcases discrete with eq|large
  · rw [ite_eq_left eq] at raw
    subst r
    constructor <;> linarith
  · rw [ite_eq_right (by linarith : r ≠ 2)] at raw
    constructor <;> nlinarith

theorem scoreMargin {d u v a b : ℝ} (small : |d| < 1/2)
    (margin : b + 1/2 ≤ a) (cu : 0 ≤ u ∧ u ≤ 1) (cv : 0 ≤ v ∧ v ≤ 1) :
    b - d*v < a - d*u := by
  obtain ⟨lo,hi⟩ := abs_lt.mp small
  rcases le_total 0 d with pos|neg
  · nlinarith [mul_le_of_le_one_right pos cu.2,mul_nonneg pos cv.1]
  · nlinarith [mul_le_of_le_one_right (neg_nonneg.mpr neg) cv.2,
      mul_nonneg (neg_nonneg.mpr neg) cu.1]

end HogewegCycle
