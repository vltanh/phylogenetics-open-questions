import Mathlib

set_option autoImplicit false

namespace PatternPruning

/-- The branching shape of an ordinary species tree. Population propagation
is charged once per vertex, including an optional stem above the root. -/
inductive CostShape where
  | leaf
  | fork (left right : CostShape)

namespace CostShape

def leaves : CostShape → ℕ
  | .leaf => 1
  | .fork l r => leaves l + leaves r

def vertices : CostShape → ℕ
  | .leaf => 1
  | .fork l r => vertices l + vertices r + 1

/-- Cubic count vectors give a convolution envelope a^3 b^3. -/
def forkWork : CostShape → ℕ
  | .leaf => 0
  | .fork l r => forkWork l + forkWork r + leaves l ^ 3 * leaves r ^ 3

/-- Sparse degree-n Horner propagation costs O(n^4) per population edge. -/
def fourthWork : CostShape → ℕ
  | .leaf => 1
  | .fork l r => fourthWork l + fourthWork r + (leaves l + leaves r) ^ 4

theorem leaves_positive (T : CostShape) : 0 < leaves T := by
  induction T with
  | leaf => simp [leaves]
  | fork l r hl hr => simp only [leaves]; omega

theorem vertices_identity (T : CostShape) : vertices T + 1 = 2 * leaves T := by
  induction T with
  | leaf => norm_num [vertices, leaves]
  | fork l r hl hr => simp only [vertices, leaves]; omega

theorem sixth_power_cross (a b : ℕ) :
    a ^ 6 + b ^ 6 + 20 * (a ^ 3 * b ^ 3) ≤ (a + b) ^ 6 := by
  calc
    _ ≤ a ^ 6 + b ^ 6 + 20 * (a ^ 3 * b ^ 3) +
        (6*a^5*b + 15*a^4*b^2 + 15*a^2*b^4 + 6*a*b^5) := Nat.le_add_right _ _
    _ = _ := by ring

/-- The expensive convolutions telescope across the tree. -/
theorem forkWork_bound (T : CostShape) :
    20 * forkWork T + leaves T ≤ leaves T ^ 6 := by
  induction T with
  | leaf => norm_num [forkWork, leaves]
  | fork l r hl hr =>
      have hc := sixth_power_cross (leaves l) (leaves r)
      simp only [forkWork, leaves]
      nlinarith

theorem fourthWork_bound_aux (T : CostShape) (N : ℕ) (hN : leaves T ≤ N) :
    fourthWork T ≤ vertices T * N ^ 4 := by
  induction T generalizing N with
  | leaf =>
      simp only [leaves] at hN
      simpa only [fourthWork, vertices, one_mul, one_pow] using pow_le_pow_left' hN 4
  | fork l r hl hr =>
      have hlN : leaves l ≤ N := by simp only [leaves] at hN; omega
      have hrN : leaves r ≤ N := by simp only [leaves] at hN; omega
      have hp := pow_le_pow_left' hN 4
      have hleft := hl N hlN
      have hright := hr N hrN
      simp only [leaves] at hp
      simp only [fourthWork, vertices]
      nlinarith

theorem fourthWork_bound (T : CostShape) : fourthWork T ≤ 2 * leaves T ^ 6 := by
  have h := fourthWork_bound_aux T (leaves T) le_rfl
  have hn := vertices_identity T
  have hp : leaves T ^ 5 ≤ leaves T ^ 6 :=
    pow_le_pow_right₀ (leaves_positive T) (by norm_num)
  calc
    fourthWork T ≤ vertices T * leaves T ^ 4 := h
    _ ≤ (2 * leaves T) * leaves T ^ 4 := by
      exact Nat.mul_le_mul_right _ (by omega)
    _ = 2 * leaves T ^ 5 := by ring
    _ ≤ 2 * leaves T ^ 6 := Nat.mul_le_mul_left 2 hp

/-- Constants for individual arithmetic updates are independent of n. -/
theorem normalized_work_bound (T : CostShape) :
    forkWork T + fourthWork T ≤ 3 * leaves T ^ 6 := by
  have hf := forkWork_bound T
  have he := fourthWork_bound T
  omega

end CostShape

theorem cubic_vector_bound (n : ℕ) (hn : 0 < n) : (n+1)^3 ≤ 8*n^3 := by
  have h : n+1 ≤ 2*n := by omega
  calc
    (n+1)^3 ≤ (2*n)^3 := pow_le_pow_left' h 3
    _ = 8*n^3 := by ring

theorem sum_cubes_le_cube_sum (sizes : List ℕ) :
    (sizes.map (fun n => n^3)).sum ≤ sizes.sum^3 := by
  induction sizes with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      calc
        a^3 + (l.map (fun n => n^3)).sum ≤ a^3 + l.sum^3 := Nat.add_le_add_left ih _
        _ ≤ a^3 + l.sum^3 + (3*a^2*l.sum + 3*a*l.sum^2) := Nat.le_add_right _ _
        _ = (a+l.sum)^3 := by ring

/-- Completed siblings retained during depth-first evaluation have disjoint
leaf sets. Their cubic capacities sum to at most the total cubic capacity. -/
theorem retained_subtree_capacity (sizes : List ℕ) (n : ℕ) (h : sizes.sum ≤ n) :
    (sizes.map (fun m => m^3)).sum ≤ n^3 :=
  (sum_cubes_le_cube_sum sizes).trans (pow_le_pow_left' h 3)

end PatternPruning
