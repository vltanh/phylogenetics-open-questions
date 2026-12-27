import FlowBounds.Flows

noncomputable section
open scoped BigOperators
open Finset

namespace FlowBounds

theorem allocated_capacity {a r : ℝ} (ha : 0 < a) (h : r ≤ a ^ 2) :
    r / a ^ 2 ≤ 1 := by
  have he : a ^ 2 * (r / a ^ 2) = r := by
    field_simp [ne_of_gt ha]
    <;> ring
  have hp : 0 < a ^ 2 := sq_pos_of_pos ha
  nlinarith

section Construction
variable {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
variable {C : Axis K I J → Axis K I J → Prop} {a : I → ℝ} {b : J → ℝ}

def fromAllocation (z : AllocationCertificate C a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) : CoefficientCertificate C where
  alpha i j := Real.sqrt (z.x i j) / a i
  beta i j := Real.sqrt (z.y i j) / b j
  mu i := Real.sqrt (1 - rowSum z.x i / a i ^ 2)
  nu j := Real.sqrt (1 - colSum z.y j / b j ^ 2)
  left_budget i := by
    have hcap := allocated_capacity (ha i) (z.row_capacity i)
    have hsum : (∑ j, (Real.sqrt (z.x i j) / a i) ^ 2) = rowSum z.x i / a i ^ 2 := by
      calc
        _ = ∑ j, z.x i j / a i ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [div_pow, Real.sq_sqrt (z.x_nonneg i j)]
        _ = _ := by rw [← Finset.sum_div]; rfl
    rw [hsum, Real.sq_sqrt (sub_nonneg.mpr hcap)]
    ring
  right_budget j := by
    have hcap := allocated_capacity (hb j) (z.col_capacity j)
    have hsum : (∑ i, (Real.sqrt (z.y i j) / b j) ^ 2) = colSum z.y j / b j ^ 2 := by
      calc
        _ = ∑ i, z.y i j / b j ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [div_pow, Real.sq_sqrt (z.y_nonneg i j)]
        _ = _ := by rw [← Finset.sum_div]; rfl
    rw [hsum, Real.sq_sqrt (sub_nonneg.mpr hcap)]
    ring
  support i j hc := by simp [z.x_support i j hc]

theorem allocation_product (z : AllocationCertificate C a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (i : I) (j : J) :
    (fromAllocation z ha hb).alpha i j * (fromAllocation z ha hb).beta i j * a i * b j =
      Real.sqrt (z.x i j) * Real.sqrt (z.y i j) := by
  change (Real.sqrt (z.x i j) / a i) * (Real.sqrt (z.y i j) / b j) * a i * b j = _
  field_simp [ne_of_gt (ha i), ne_of_gt (hb j)]
  <;> ring

theorem allocation_endpoint_sq (z : AllocationCertificate C a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (c d : K → ℝ) :
    l2 (lift (fromAllocation z ha hb) (start c a) -
      lift (fromAllocation z ha hb) (finish d b)) ^ 2 =
        baseline c d a b + 2 * allocationValue z.x z.y := by
  rw [← lift_sub, lift_sq, endpoint_baseline]
  have ht (i : I) (j : J) :
      (fromAllocation z ha hb).alpha i j * (fromAllocation z ha hb).beta i j *
        (start (J := J) c a - finish (I := I) d b) (.inr (.inl i)) *
        (start (J := J) c a - finish (I := I) d b) (.inr (.inr j)) =
          -(Real.sqrt (z.x i j) * Real.sqrt (z.y i j)) := by
    simp only [Pi.sub_apply, start, finish, sub_zero, zero_sub]
    have h := allocation_product z ha hb i j
    nlinarith
  simp_rw [ht]
  simp only [Finset.sum_neg_distrib]
  unfold allocationValue
  ring

/-- General sparse allocation lower bound, containing incomplete-flow bounds. -/
theorem allocation_lower_bound (z : AllocationCertificate C a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (c d : K → ℝ)
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b)) :
    baseline c d a b + 2 * allocationValue z.x z.y ≤
      intrinsicDistance C (start c a) (finish d b) ^ 2 := by
  have h := lift_intrinsic_lower (fromAllocation z ha hb) hx hy
  have hs := (sq_le_sq₀ (l2_nonneg _) (intrinsic_nonneg hx hy)).2 h
  rw [allocation_endpoint_sq z ha hb c d] at hs
  exact hs

/-- A saturated lower certificate plus an explicit path proves exactness. No
optimality assertion about that path is required as an assumption. -/
theorem exact_of_saturated_path (z : AllocationCertificate C a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (c d : K → ℝ)
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b))
    (p : Chain C (start c a) (finish d b))
    (hsat : p.length ^ 2 = baseline c d a b + 2 * allocationValue z.x z.y) :
    intrinsicDistance C (start c a) (finish d b) ^ 2 =
      baseline c d a b + 2 * allocationValue z.x z.y := by
  have hl := allocation_lower_bound z ha hb c d hx hy
  have hu := (sq_le_sq₀ (intrinsic_nonneg hx hy) (chain_length_nonneg p)).2
    (intrinsic_le_chain p)
  rw [hsat] at hu
  exact le_antisymm hu hl

end Construction

/-- The scalar rotated-cone inequality behind weak duality. -/
theorem rotated_cone_weak_dual {x y t leftDual μ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hLeftDual : 0 ≤ leftDual) (hμ : 0 ≤ μ)
    (ht : 0 ≤ t) (hcone : t ^ 2 ≤ x * y) (hdual : 1 ≤ 4 * leftDual * μ) :
    t ≤ leftDual * x + μ * y := by
  have hgap := mul_nonneg (sub_nonneg.mpr hdual) (mul_nonneg hx hy)
  have hs := sq_nonneg (leftDual * x - μ * y)
  have hz : 0 ≤ leftDual * x + μ * y := add_nonneg (mul_nonneg hLeftDual hx) (mul_nonneg hμ hy)
  apply (sq_le_sq₀ ht hz).mp
  nlinarith

/-- Dual feasibility is exactly the non-overlap ordering of disappearance and
appearance times in the explicit path described in the paper. -/
theorem dual_time_order {leftDual μ : ℝ} (hLeftDual : 0 ≤ leftDual) (hμ : 0 ≤ μ) :
    1 / (1 + 2 * leftDual) ≤ 2 * μ / (1 + 2 * μ) ↔ 1 ≤ 4 * leftDual * μ := by
  have hl : 0 < 1 + 2 * leftDual := by linarith
  have hr : 0 < 1 + 2 * μ := by linarith
  rw [div_le_div_iff₀ hl hr]
  constructor <;> intro h <;> nlinarith

theorem dual_energy_identity {leftDual μ a b : ℝ} (hLeftDual : 0 ≤ leftDual) (hμ : 0 ≤ μ) :
    a ^ 2 / (1 / (1 + 2 * leftDual)) + b ^ 2 / (1 - 2 * μ / (1 + 2 * μ)) =
      a ^ 2 + b ^ 2 + 2 * (leftDual * a ^ 2 + μ * b ^ 2) := by
  have hl : 1 + 2 * leftDual ≠ 0 := by linarith
  have hr : 1 + 2 * μ ≠ 0 := by linarith
  have hd : 1 - 2 * μ / (1 + 2 * μ) = 1 / (1 + 2 * μ) := by
    field_simp [hr]
    <;> ring
  rw [hd]
  field_simp [hl, hr]
  <;> ring

end FlowBounds
