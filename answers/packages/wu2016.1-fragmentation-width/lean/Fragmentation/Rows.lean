module

public import Fragmentation.Fits
public import Fragmentation.StateBound

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

theorem box_length (b : Counts) : (box (b.map dirac)).length = b.prod := by
  induction b with
  | nil => rfl
  | cons a b ih =>
      simp only [List.map_cons, box, List.length_flatMap, List.length_map, ih,
        List.map_const', List.sum_replicate, List.length_range, dirac, smul_eq_mul, List.prod_cons]

/-- `lemma:box` A cut uses at most the full volume of its box. -/
theorem packed_bound (P : Schedule) : P.cut.rows.length ≤ P.bounds.prod := by
  rw [Schedule.rows, pack, List.length_map, ← box_length]
  apply List.Nodup.length_le_of_subset (nodup_toList _)
  intro r hr
  obtain ⟨z,hz,hr⟩ := (mem_keys _ r).mp hr
  exact (schedule_fits _ z hz).box_subset hr

theorem grid_length (N : ℕ) (c : ℕ → ℕ → ℝ) (L : Axes) :
    (gridRows N c L).length = (N+1)^2 := by
  simp [gridRows, List.length_flatMap, List.map_const', Node, sq]

theorem join_length (plan : AssemblyPlan) (M R : Mixture) :
    (combine plan M R).length = M.length * R.length := by
  simp [combine, List.length_flatMap, List.map_const']

theorem branch_length (n d : ℕ) (hd : d ≤ n) (c : ℕ → ℕ → ℝ) (P : Schedule)
    (hp : P.bounds.sum ≤ n) :
    (advance d c P.rows).length ≤ P.rows.length * (n+1)^2 := by
  simp only [advance, List.length_flatMap, List.length_map, grid_length]
  have e : P.rows.length * (n+1)^2 = (P.rows.map (fun _ => (n+1)^2)).sum := by
    simp [List.map_const']
  rw [e]
  apply List.sum_le_sum
  intro z hz
  have h := (schedule_fits P z hz).sum.trans hp
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (max_le hd h) 1) _

theorem Budget.cap {n V : ℕ} {P : Schedule} (h : Budget n V P) : P.bounds.sum ≤ n := by
  induction P with
  | seed _ => exact h
  | branch _ _ _ ih => exact ih h.1
  | join _ _ _ _ _ => exact h.2.2
  | cut _ ih => exact ih h.1

/-- `thm:width` Row growth depends on branches and cut inputs in the current region. -/
theorem scheduled_bound (n V : ℕ) (P : Schedule) (h : Budget n V P) :
    P.rows.length ≤ (n+1)^(2 * P.branches) * V^P.inputs := by
  induction P with
  | seed F => simp [Schedule.rows, Schedule.branches, Schedule.inputs]
  | branch d c P ih =>
      rw [Schedule.rows, Schedule.branches, Schedule.inputs]
      apply (branch_length n d h.2 c P h.1.cap).trans
      apply (Nat.mul_le_mul_right _ (ih h.1)).trans
      rw [mul_add, mul_one, pow_add]
      exact le_of_eq (by ring)
  | join plan P Q ihP ihQ =>
      rw [Schedule.rows, Schedule.branches, Schedule.inputs, join_length]
      apply (Nat.mul_le_mul (ihP h.1) (ihQ h.2.1)).trans
      rw [mul_add, pow_add, pow_add]
      exact le_of_eq (by ring)
  | cut P ih =>
      simpa [Schedule.branches, Schedule.inputs] using (packed_bound P).trans h.2

/-- `ex:cherries` Independent cherries give exponential volume and quadratic row count. -/
theorem wide_example (k : ℕ) (c : ℕ → ℕ → ℝ) :
    let P := Schedule.branch (2*k) c (.seed (cherries k))
    P.bounds.prod = 2^k ∧ P.rows.length = (2*k+1)^2 := by
  have he : counts (cherries k) = List.replicate k 2 := by
    simp [counts, cherries]
  simp [Schedule.rows, Schedule.bounds, advance, grid_length, he, capacity, dirac, mul_comm]

end Fragmentation
