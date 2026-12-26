import NNIParsimony.Algebra
import NNIParsimony.Path

set_option autoImplicit false

namespace NNIParsimony
open Polynomial

theorem forest_coeff_zero (ns : List ℕ) : (forestPoly ns).coeff 0 = 1 := by
  induction ns with
  | nil => simp [forestPoly]
  | cons n ns ih => simp [forestPoly, coeff_mul, path_coeff_zero, ih]

theorem trimmed_sum_lt (a b : ℕ) (ns : List ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((a - 2) :: (b - 2) :: ns).sum < (a :: b :: ns).sum := by
  simp only [List.sum_cons]
  omega

theorem trimmed_sum_ge (a b : ℕ) (ns : List ℕ) :
    (a :: b :: ns).sum ≤ ((a - 2) :: (b - 2) :: ns).sum + 4 := by
  simp only [List.sum_cons]
  omega

/-- A path minimizes the adjacent coefficient difference in the increasing range.

The proof's recursion is lexicographic in (number of vertices, number of
components).  Joining components keeps the former and decreases the latter;
the endpoint-deletion correction decreases the former. -/
theorem forest_gap_lower (ns : List ℕ) (j : ℕ) (hn : 3 * j + 1 ≤ ns.sum) :
    coeffGap (pathPoly ns.sum) j ≤ coeffGap (forestPoly ns) j := by
  cases ns with
  | nil => simp at hn
  | cons a tail =>
    cases tail with
    | nil => simp [forestPoly]
    | cons b rest =>
      by_cases ha0 : a = 0
      · subst a
        have h := forest_gap_lower (b :: rest) j (by simpa using hn)
        simpa [forestPoly, pathPoly] using h
      by_cases hb0 : b = 0
      · subst b
        have h := forest_gap_lower (a :: rest) j (by simpa using hn)
        simpa [forestPoly, pathPoly] using h
      have ha : 0 < a := Nat.pos_of_ne_zero ha0
      have hb : 0 < b := Nat.pos_of_ne_zero hb0
      have hjoin : 3 * j + 1 ≤ ((a + b) :: rest).sum := by
        simpa [List.sum_cons, Nat.add_assoc] using hn
      have hj := forest_gap_lower ((a + b) :: rest) j hjoin
      have hs : ((a + b) :: rest).sum = (a :: b :: rest).sum := by
        simp [Nat.add_assoc]
      rw [hs] at hj
      have hcor : 0 ≤ coeffGap (4 * X ^ 2 * forestPoly ((a - 2) :: (b - 2) :: rest)) j := by
        cases j with
        | zero => simp [gap_shift_zero]
        | succ j =>
          cases j with
          | zero => simp [gap_shift_one, forest_coeff_zero]
          | succ j =>
            have hsize := trimmed_sum_ge a b rest
            have hrange : 3 * j + 1 ≤ ((a - 2) :: (b - 2) :: rest).sum := by omega
            have hr := forest_gap_lower ((a - 2) :: (b - 2) :: rest) j hrange
            have hp : 0 < coeffGap (pathPoly (((a - 2) :: (b - 2) :: rest).sum)) j :=
              sub_pos.mpr (path_coeff_increasing _ j hrange)
            rw [show j + 1 + 1 = j + 2 by omega, gap_shift_two]
            have : 0 < coeffGap (forestPoly ((a - 2) :: (b - 2) :: rest)) j :=
              lt_of_lt_of_le hp hr
            positivity
      rw [forest_join a b rest ha hb, gap_add]
      exact le_trans hj (le_add_of_nonneg_right hcor)
termination_by (ns.sum, ns.length)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  all_goals omega

theorem forest_coeff_increasing (ns : List ℕ) (j : ℕ) (hn : 3 * j + 1 ≤ ns.sum) :
    (forestPoly ns).coeff j < (forestPoly ns).coeff (j + 1) := by
  have hp : 0 < coeffGap (pathPoly ns.sum) j :=
    sub_pos.mpr (path_coeff_increasing ns.sum j hn)
  have hf := lt_of_lt_of_le hp (forest_gap_lower ns j hn)
  exact sub_pos.mp hf

end NNIParsimony
