import NNINeighborhoods.Defs
namespace NNINeighborhoods
open Polynomial

/-- A list retains multiplicity: equal distances of different targets count
separately, while no target is counted twice in a component's input list. -/
def costPolynomial (costs : List ℕ) : Polynomial ℕ :=
  (costs.map (fun c => X ^ c)).sum

def pairCosts (xs ys : List ℕ) : List ℕ :=
  xs.flatMap (fun x => ys.map (fun y => x + y))

def componentCosts : List (List ℕ) → List ℕ
  | [] => [0]
  | costs :: rest => pairCosts costs (componentCosts rest)

theorem cost_polynomial_append (xs ys : List ℕ) :
    costPolynomial (xs ++ ys) = costPolynomial xs + costPolynomial ys := by
  simp [costPolynomial, List.map_append, List.sum_append]

theorem cost_polynomial_shift (a : ℕ) (xs : List ℕ) :
    costPolynomial (xs.map (fun x => a + x)) = X ^ a * costPolynomial xs := by
  induction xs with
  | nil => simp [costPolynomial]
  | cons x xs ih =>
      simp only [List.map_cons, costPolynomial, List.sum_cons] at ih ⊢
      rw [ih]
      simp [pow_add, mul_add]

theorem cost_polynomial_product (xs ys : List ℕ) :
    costPolynomial (pairCosts xs ys) = costPolynomial xs * costPolynomial ys := by
  induction xs with
  | nil => simp [pairCosts, costPolynomial]
  | cons x xs ih =>
      simp only [pairCosts, List.flatMap_cons] at ih ⊢
      rw [cost_polynomial_append, cost_polynomial_shift, ih]
      simp [costPolynomial, add_mul]

theorem component_cost_polynomial (components : List (List ℕ)) :
    costPolynomial (componentCosts components) =
      (components.map costPolynomial).prod := by
  induction components with
  | nil => simp [componentCosts, costPolynomial]
  | cons costs rest ih =>
      simp [componentCosts, cost_polynomial_product, ih]

/-- Exact weighted enumeration of a disjoint family of scaffold fibres. The
input contains the literal local target-distance lists, not assumed sphere
cardinalities. This is the algebraic part of both global counting formulas. -/
theorem scaffold_fiber_enumeration (fibers : List (List (List ℕ))) :
    costPolynomial (fibers.flatMap componentCosts) =
      (fibers.map (fun components => (components.map costPolynomial).prod)).sum := by
  induction fibers with
  | nil => simp [costPolynomial]
  | cons components rest ih =>
      simp [List.flatMap_cons, cost_polynomial_append, component_cost_polynomial, ih]

theorem port_polynomial_four : portPolynomial 4 = 6 * X := by
  norm_num [portPolynomial, localPolynomial, multiplicity] <;> ring

theorem port_polynomial_five : portPolynomial 5 = 120 * X ^ 2 + 30 * X ^ 3 := by
  norm_num [portPolynomial, localPolynomial, multiplicity] <;> ring

theorem port_polynomial_six : portPolynomial 6 =
    3600 * X ^ 3 + 3720 * X ^ 4 + 360 * X ^ 5 := by
  norm_num [portPolynomial, localPolynomial, multiplicity] <;> ring

theorem port_polynomial_seven : portPolynomial 7 =
    141120 * X ^ 4 + 297360 * X ^ 5 := by
  norm_num [portPolynomial, localPolynomial, multiplicity] <;> ring

theorem port_polynomial_eight : portPolynomial 8 = 6793920 * X ^ 5 := by
  norm_num [portPolynomial, localPolynomial, multiplicity] <;> ring

theorem consumed_excess_identity (p : DegreeProfile) :
    consumed p = excess p + ∑ i, p i := by
  unfold consumed excess
  calc
    ∑ i, (i.val + 2) * p i = ∑ i, ((i.val + 1) * p i + p i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, (i.val + 1) * p i) + ∑ i, p i := Finset.sum_add_distrib

theorem scaffold_vertex_identity (n : ℕ) (p : DegreeProfile)
    (hvalid : consumed p ≤ n - 2) : internalVertices n p + excess p = n - 2 := by
  have h := consumed_excess_identity p
  unfold internalVertices binaryVertices
  omega

theorem profiles_five_complete (p : DegreeProfile) :
    p ∈ profilesFive ↔ excess p ≤ 5 := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    apply Finset.mem_filter.mpr
    refine ⟨?_, hp⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_range.mpr
    have hterm : (i.val + 1) * p i ≤ excess p := by
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hleft : p i ≤ (i.val + 1) * p i := by nlinarith
    omega

theorem profiles_five_count : profilesFive.card = 19 := by decide

end NNINeighborhoods
