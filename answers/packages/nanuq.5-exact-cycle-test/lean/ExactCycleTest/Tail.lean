module

public import ExactCycleTest.Grid
public import ExactCycleTest.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem upper_three (f : Axis → ℝ) (i : Axis) :
    f i ≤ max (f 0) (max (f 1) (f 2)) := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

theorem maximum_three (f : Axis → ℝ) (e : Equiv.Perm Axis) :
    max (f (e 0)) (max (f (e 1)) (f (e 2))) = max (f 0) (max (f 1) (f 2)) := by
  apply le_antisymm
  · exact max_le (upper_three f _) (max_le (upper_three f _) (upper_three f _))
  · have aux (i : Axis) : f i ≤ max (f (e 0)) (max (f (e 1)) (f (e 2))) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        upper_three (f ∘ e) (e.symm i)
    exact max_le (aux _) (max_le (aux _) (aux _))

theorem likelihood_perm (p : CF) (y : Counts) (e : Equiv.Perm Axis) :
    likelihood (p ∘ e) (y ∘ e) = likelihood p y :=
  Equiv.prod_comp e fun i => p i ^ y i

theorem branch_perm (i : Axis) (x : ℝ) (e : Equiv.Perm Axis) :
    branch i x ∘ e = branch (e.symm i) x := by
  funext j
  simp only [Function.comp_apply, branch, Equiv.symm_apply_eq]

theorem ratio_perm (a : ℝ) (n : ℕ) (y : Counts) (e : Equiv.Perm Axis) :
    ratio a n (y ∘ e) = ratio a n y := by
  have h i : branchMLE a n (y ∘ e) i = branchMLE a n y (e i) := by
    unfold branchMLE
    rw [← likelihood_perm _ y e, branch_perm, Equiv.symm_apply_apply]
    rfl
  unfold ratio
  rw [h, h, h, maximum_three, ← likelihood_perm (empirical n y) y e]
  rfl

theorem multiplicity_perm (n : ℕ) {c d : Cell} (hc : c ∈ grid n) (hd : d ∈ grid n)
    (e : Equiv.Perm Axis) (h : obs n d = obs n c ∘ e) :
    multiplicity n c = multiplicity n d := by
  have he := factorial_product hd
  rw [h, show (∏ i, ((obs n c ∘ e) i).factorial) = ∏ i, (obs n c i).factorial from
    Equiv.prod_comp e (fun i => (obs n c i).factorial)] at he
  apply Nat.eq_of_mul_eq_mul_right _ ((factorial_product hc).trans he.symm)
  rw [Fin.prod_univ_three]
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (Nat.factorial_pos _)

theorem trinomial_perm (a : ℝ) (n : ℕ) (p : CF) (s : ℝ) (e : Equiv.Perm Axis) :
    trinomialTail a n p s = trinomialTail a n (p ∘ e) s := by
  rw [trinomial_grid, trinomial_grid]
  apply grid_bijection n e
  intro c hc d hd h
  unfold mass
  rw [h, ratio_perm, likelihood_perm, multiplicity_perm n hc hd e h]

theorem binomial_split (n m j : ℕ) (x : ℝ) (hj : j ≤ n-m) :
    (n.choose m : ℝ) * ((n - m).choose j : ℝ) * likelihood (branch 0 x) (row n m j)
      = binom (n-m) (1/2) j * binom n x m := by
  unfold likelihood
  rw [Fin.prod_univ_three]
  norm_num [row, branch, binom]
  have hp : ((1-x)/2)^j*((1-x)/2)^(n-m-j) = ((1-x)/2)^(n-m) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hq : (1/2 : ℝ)^j*(1/2 : ℝ)^(n-m-j) = (1/2 : ℝ)^(n-m) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [mul_assoc (x^m), hp]
  rw [mul_assoc (((n-m).choose j):ℝ), hq, div_pow, div_pow, one_pow]
  ring

theorem tail_identity (a s x : ℝ) (n : ℕ) (i : Axis) :
    trinomialTail a n (branch i x) s = bernstein n (tailControls a n s) x := by
  rw [trinomial_perm a n _ s (Equiv.swap i 0), branch_perm, Equiv.symm_swap,
    Equiv.swap_apply_left]
  unfold trinomialTail bernstein tailControls
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  split
  · exact binomial_split n m j x (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · exact (zero_mul _).symm

set_option linter.unusedVariables false in
theorem tail_polynomial (a s x : ℝ) (n : ℕ) (i : Axis) (hn : 0 < n)
    (ha : 0 ≤ a) (hlt : a < 1) (hx : a ≤ x) (hx1 : x ≤ 1) :
    trinomialTail a n (branch i x) s = bernstein n (tailControls a n s) x := by
  exact tail_identity a s x n i

end ExactCycleTest
