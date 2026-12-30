module

public import Fragmentation.TreeDefs
public import Fragmentation.Clock
public import Fragmentation.Schedule

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

/-- `prop:root` Zero survival implements the infinite branch. -/
theorem root_coefficients : history 0 = rootRate := by
  funext a d
  unfold history rootRate
  split
  · split
    · rw [show a-d = 1 by omega, root_history]
    · exact stop_early _ _ (by omega)
  · split
    · omega
    · rfl

/-- `cor:calendar` Finite branch kernels realize the prescribed time integrals. -/
theorem duration_exact (P : Calendar) : P.table.program = P.integrals := by
  induction P with
  | seed _ => rfl
  | branch n t P ih =>
      rw [Calendar.table, Schedule.program, Calendar.integrals, history_integral, ih]
  | join plan P Q ihP ihQ =>
      rw [Calendar.table, Schedule.program, Calendar.integrals, ihP, ihQ]
  | cut _ ih => exact ih

/-- `cor:calendar` Including the infinite root gives the scheduled likelihood. -/
theorem calendar_likelihood (P : Calendar) (n : ℕ) :
    fineEval (P.root n) completed = mass (P.output n).rows completedCounts := by
  rw [← schedule_likelihood, Calendar.output, Schedule.program, root_coefficients,
    duration_exact, Calendar.root]

theorem single_finish (R d : ℕ) :
    coarseIter d completedCounts [R] = if d+1 = R then 1 else 0 := by
  induction d generalizing R with
  | zero => simp [coarseIter, completedCounts, eq_comm]
  | succ d ih =>
      simp only [coarseIter, coarseStep, nextCounts, List.map_nil, List.append_nil]
      split
      · simp only [sumR_cons, sumR_nil, add_zero, ih]
        split_ifs <;> first | rfl | omega
      · rw [sumR_nil]
        split <;> first | rfl | omega

/-- `prop:root` The root test on a single component has the reciprocal product weight. -/
theorem single_root (R n : ℕ) (hR : 0 < R) (hn : R-1 ≤ n) :
    coarseBranch n (fun r => history 0 r.sum) completedCounts [R] =
      ∏ j ∈ range (R-1), (pairs (j+2))⁻¹ := by
  rw [root_coefficients, coarseBranch, sum_eq_single_of_mem (R-1) (mem_range.mpr (by omega))]
  · simp [rootRate, single_finish, show R-1+1 = R by omega]
  · intro d _ hd
    simp [single_finish, show d+1 ≠ R by omega]

end Fragmentation
