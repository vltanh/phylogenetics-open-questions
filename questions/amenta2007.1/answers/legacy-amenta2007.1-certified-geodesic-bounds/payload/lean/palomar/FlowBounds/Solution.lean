import FlowBounds.Main

noncomputable section

namespace FlowBoundsChallenge
open FlowBounds
open scoped BigOperators

/-- Paper Theorem 1. -/
theorem allocation_lower_bound {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} {a : I → ℝ} {b : J → ℝ} (z : AllocationCertificate C a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (c d : K → ℝ)
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b)) :
    baseline c d a b + 2 * allocationValue z.x z.y ≤
      intrinsicDistance C (start c a) (finish d b) ^ 2 := by
  exact FlowBounds.allocation_lower_bound z ha hb c d hx hy

/-- Paper Theorem 2. -/
theorem flow_lower_bound {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} {a A : I → ℝ} {b B : J → ℝ} (q : FlowCertificate C a b A B)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (c d : K → ℝ)
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b)) :
    baseline c d a b + 2 * correction q.q A B ≤
      intrinsicDistance C (start c a) (finish d b) ^ 2 := by
  exact FlowBounds.flow_lower_bound q ha hb c d hx hy

/-- Paper Corollary 3. -/
theorem exact_of_saturated_path {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} {a : I → ℝ} {b : J → ℝ} (z : AllocationCertificate C a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (c d : K → ℝ)
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b))
    (p : Chain C (start c a) (finish d b))
    (hsat : p.length ^ 2 = baseline c d a b + 2 * allocationValue z.x z.y) :
    intrinsicDistance C (start c a) (finish d b) ^ 2 =
      baseline c d a b + 2 * allocationValue z.x z.y := by
  exact FlowBounds.exact_of_saturated_path z ha hb c d hx hy p hsat

/-- Paper Lemma 4. -/
theorem normalized_value_le_one {I J : Type*} [Fintype I] [Fintype J]
    (q : I → J → ℝ) (a : I → ℝ) (A : ℝ) (hA : 0 < A)
    (hnorm : ∑ i, a i ^ 2 = A ^ 2)
    (hcap : ∀ i, A ^ 2 * rowSum q i ≤ a i ^ 2) : flowValue q ≤ 1 := by
  exact FlowBounds.normalized_value_le_one q a A hA hnorm hcap

/-- Paper Theorem 5(a). -/
theorem gap_identity {H : Type*} [Fintype H] (c : ℝ) (A B f : H → ℝ) :
    upperSquared c A B - lowerSquared c A B f = deficit A B f := by
  exact FlowBounds.gap_identity c A B f

/-- Paper Theorem 5(b). -/
theorem lower_monotone {H : Type*} [Fintype H] (c : ℝ) (A B f g : H → ℝ)
    (hA : ∀ h, 0 ≤ A h) (hB : ∀ h, 0 ≤ B h) (hfg : ∀ h, f h ≤ g h) :
    lowerSquared c A B f ≤ lowerSquared c A B g := by
  exact FlowBounds.lower_monotone c A B f g hA hB hfg

/-- Paper Theorem 5(c). -/
theorem uniform_deficit_bound {H : Type*} [Fintype H] (c δ : ℝ) (A B f : H → ℝ)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hA : ∀ h, 0 ≤ A h) (hB : ∀ h, 0 ≤ B h)
    (hf : ∀ h, 1 - δ ≤ f h) :
    (1 - δ / 2) * upperSquared c A B ≤ lowerSquared c A B f := by
  exact FlowBounds.uniform_deficit_bound c δ A B f hc hδ hA hB hf

/-- Paper Theorem 5(d). -/
theorem certified_relative_error {D U2 L2 ε : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U2) (hε : 0 ≤ ε)
    (hlower : L2 ≤ D ^ 2) (hstop : U2 ≤ (1 + ε) ^ 2 * L2) :
    Real.sqrt U2 ≤ (1 + ε) * D := by
  exact FlowBounds.certified_relative_error hD hU hε hlower hstop

/-- Paper Theorem 5(e). -/
theorem balanced_block_sharp (δ : ℝ) :
    upperSquared (H := Unit) 0 (fun _ => 1) (fun _ => 1) = 4 ∧
    lowerSquared (H := Unit) 0 (fun _ => 1) (fun _ => 1) (fun _ => 1 - δ) = 4 - 2 * δ := by
  exact FlowBounds.balanced_block_sharp δ

/-- Paper Proposition 6(a). -/
theorem rotated_cone_weak_dual {x y t leftDual μ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hLeftDual : 0 ≤ leftDual) (hμ : 0 ≤ μ)
    (ht : 0 ≤ t) (hcone : t ^ 2 ≤ x * y) (hdual : 1 ≤ 4 * leftDual * μ) :
    t ≤ leftDual * x + μ * y := by
  exact FlowBounds.rotated_cone_weak_dual hx hy hLeftDual hμ ht hcone hdual

/-- Paper Proposition 6(b). -/
theorem dual_time_order {leftDual μ : ℝ} (hLeftDual : 0 ≤ leftDual) (hμ : 0 ≤ μ) :
    1 / (1 + 2 * leftDual) ≤ 2 * μ / (1 + 2 * μ) ↔ 1 ≤ 4 * leftDual * μ := by
  exact FlowBounds.dual_time_order hLeftDual hμ

/-- Paper Proposition 6(c). -/
theorem dual_energy_identity {leftDual μ a b : ℝ} (hLeftDual : 0 ≤ leftDual) (hμ : 0 ≤ μ) :
    a ^ 2 / (1 / (1 + 2 * leftDual)) + b ^ 2 / (1 - 2 * μ / (1 + 2 * μ)) =
      a ^ 2 + b ^ 2 + 2 * (leftDual * a ^ 2 + μ * b ^ 2) := by
  exact FlowBounds.dual_energy_identity hLeftDual hμ

end FlowBoundsChallenge
