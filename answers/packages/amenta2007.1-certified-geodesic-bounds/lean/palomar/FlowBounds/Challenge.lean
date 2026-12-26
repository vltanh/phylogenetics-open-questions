import Mathlib

/-! Independent challenge: intentional holes occur only here. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators

namespace FlowBounds

abbrev Axis (K I J : Type*) := K ⊕ (I ⊕ J)
abbrev ImageAxis (K I J : Type*) := K ⊕ ((I × J) ⊕ (I ⊕ J))

def l2 {E : Type*} [Fintype E] (x : E → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ E)‖

def Admissible {E : Type*} (C : E → E → Prop) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ e f, x e ≠ 0 → x f ≠ 0 → C e f

def SameOrthant {E : Type*} (C : E → E → Prop) (x y : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ e, 0 ≤ y e) ∧
    ∀ e f, (x e ≠ 0 ∨ y e ≠ 0) → (x f ≠ 0 ∨ y f ≠ 0) → C e f

universe u

inductive Chain {E : Type u} (C : E → E → Prop) : (E → ℝ) → (E → ℝ) → Type u
  | nil (x) : Chain C x x
  | cons {x y z} (segment : SameOrthant C x y) (tail : Chain C y z) : Chain C x z

def Chain.length {E : Type*} [Fintype E] {C : E → E → Prop} :
    {x y : E → ℝ} → Chain C x y → ℝ
  | _, _, .nil _ => 0
  | x, _, .cons (y := y) _ p => l2 (x - y) + p.length

def intrinsicDistance {E : Type*} [Fintype E] (C : E → E → Prop)
    (x y : E → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p : Chain C x y, p.length = r}

def start {K I J : Type*} (c : K → ℝ) (a : I → ℝ) : Axis K I J → ℝ
  | .inl k => c k
  | .inr (.inl i) => a i
  | .inr (.inr _) => 0

def finish {K I J : Type*} (d : K → ℝ) (b : J → ℝ) : Axis K I J → ℝ
  | .inl k => d k
  | .inr (.inl _) => 0
  | .inr (.inr j) => b j

/-- Squared Euclidean endpoint distance, before any incompatibility correction. -/
def baseline {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    (c d : K → ℝ) (a : I → ℝ) (b : J → ℝ) : ℝ :=
  (∑ k, (c k - d k) ^ 2) + (∑ i, a i ^ 2) + ∑ j, b j ^ 2

def rowSum {I J : Type*} [Fintype J] (q : I → J → ℝ) (i : I) : ℝ := ∑ j, q i j
def colSum {I J : Type*} [Fintype I] (q : I → J → ℝ) (j : J) : ℝ := ∑ i, q i j
def flowValue {I J : Type*} [Fintype I] [Fintype J] (q : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, q i j

/-- A flow is supported on incompatible pairs. Its squared-capacity inequalities
permit arbitrary nonnegative per-axis calibration scales A and B. -/
structure FlowCertificate {K I J : Type*} [Fintype I] [Fintype J]
    (C : Axis K I J → Axis K I J → Prop)
    (a : I → ℝ) (b : J → ℝ) (A : I → ℝ) (B : J → ℝ) where
  q : I → J → ℝ
  nonneg : ∀ i j, 0 ≤ q i j
  support : ∀ i j, C (.inr (.inl i)) (.inr (.inr j)) → q i j = 0
  row_capacity : ∀ i, A i ^ 2 * rowSum q i ≤ a i ^ 2
  col_capacity : ∀ j, B j ^ 2 * colSum q j ≤ b j ^ 2

def correction {I J : Type*} [Fintype I] [Fintype J]
    (q : I → J → ℝ) (A : I → ℝ) (B : J → ℝ) : ℝ :=
  ∑ i, ∑ j, q i j * A i * B j

/-- A more general allocation certificate: each edge has its own two energy
allocations. The two allocations need not come from one normalized flow. -/
structure AllocationCertificate {K I J : Type*} [Fintype I] [Fintype J]
    (C : Axis K I J → Axis K I J → Prop) (a : I → ℝ) (b : J → ℝ) where
  x : I → J → ℝ
  y : I → J → ℝ
  x_nonneg : ∀ i j, 0 ≤ x i j
  y_nonneg : ∀ i j, 0 ≤ y i j
  x_support : ∀ i j, C (.inr (.inl i)) (.inr (.inr j)) → x i j = 0
  y_support : ∀ i j, C (.inr (.inl i)) (.inr (.inr j)) → y i j = 0
  row_capacity : ∀ i, rowSum x i ≤ a i ^ 2
  col_capacity : ∀ j, colSum y j ≤ b j ^ 2

def allocationValue {I J : Type*} [Fintype I] [Fintype J]
    (x y : I → J → ℝ) : ℝ := ∑ i, ∑ j, Real.sqrt (x i j) * Real.sqrt (y i j)

/-- The column budgets are exact. Residual coordinates absorb unused flow. -/
structure CoefficientCertificate {K I J : Type*} [Fintype I] [Fintype J]
    (C : Axis K I J → Axis K I J → Prop) where
  alpha : I → J → ℝ
  beta : I → J → ℝ
  mu : I → ℝ
  nu : J → ℝ
  left_budget : ∀ i, (∑ j, alpha i j ^ 2) + mu i ^ 2 = 1
  right_budget : ∀ j, (∑ i, beta i j ^ 2) + nu j ^ 2 = 1
  support : ∀ i j, C (.inr (.inl i)) (.inr (.inr j)) → alpha i j * beta i j = 0

def lift {K I J : Type*} [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} (w : CoefficientCertificate C)
    (x : Axis K I J → ℝ) : ImageAxis K I J → ℝ
  | .inl k => x (.inl k)
  | .inr (.inl (i, j)) => w.alpha i j * x (.inr (.inl i)) -
      w.beta i j * x (.inr (.inr j))
  | .inr (.inr (.inl i)) => w.mu i * x (.inr (.inl i))
  | .inr (.inr (.inr j)) => w.nu j * x (.inr (.inr j))

def upperSquared {H : Type*} [Fintype H] (c : ℝ) (A B : H → ℝ) : ℝ :=
  c + ∑ h, (A h + B h) ^ 2

def lowerSquared {H : Type*} [Fintype H] (c : ℝ) (A B f : H → ℝ) : ℝ :=
  c + ∑ h, (A h ^ 2 + B h ^ 2 + 2 * A h * B h * f h)

def deficit {H : Type*} [Fintype H] (A B f : H → ℝ) : ℝ :=
  2 * ∑ h, A h * B h * (1 - f h)

/-- Rooted split compatibility, used when the axes are clusters. -/
def ClusterCompatible {X : Type*} (s t : Finset X) : Prop :=
  s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

end FlowBounds
-- END SHARED DEFINITIONS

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
  sorry

/-- Paper Theorem 2. -/
theorem flow_lower_bound {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    {C : Axis K I J → Axis K I J → Prop} {a A : I → ℝ} {b B : J → ℝ} (q : FlowCertificate C a b A B)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (c d : K → ℝ)
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b)) :
    baseline c d a b + 2 * correction q.q A B ≤
      intrinsicDistance C (start c a) (finish d b) ^ 2 := by
  sorry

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
  sorry

/-- Paper Lemma 4. -/
theorem normalized_value_le_one {I J : Type*} [Fintype I] [Fintype J]
    (q : I → J → ℝ) (a : I → ℝ) (A : ℝ) (hA : 0 < A)
    (hnorm : ∑ i, a i ^ 2 = A ^ 2)
    (hcap : ∀ i, A ^ 2 * rowSum q i ≤ a i ^ 2) : flowValue q ≤ 1 := by
  sorry

/-- Paper Theorem 5(a). -/
theorem gap_identity {H : Type*} [Fintype H] (c : ℝ) (A B f : H → ℝ) :
    upperSquared c A B - lowerSquared c A B f = deficit A B f := by
  sorry

/-- Paper Theorem 5(b). -/
theorem lower_monotone {H : Type*} [Fintype H] (c : ℝ) (A B f g : H → ℝ)
    (hA : ∀ h, 0 ≤ A h) (hB : ∀ h, 0 ≤ B h) (hfg : ∀ h, f h ≤ g h) :
    lowerSquared c A B f ≤ lowerSquared c A B g := by
  sorry

/-- Paper Theorem 5(c). -/
theorem uniform_deficit_bound {H : Type*} [Fintype H] (c δ : ℝ) (A B f : H → ℝ)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hA : ∀ h, 0 ≤ A h) (hB : ∀ h, 0 ≤ B h)
    (hf : ∀ h, 1 - δ ≤ f h) :
    (1 - δ / 2) * upperSquared c A B ≤ lowerSquared c A B f := by
  sorry

/-- Paper Theorem 5(d). -/
theorem certified_relative_error {D U2 L2 ε : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U2) (hε : 0 ≤ ε)
    (hlower : L2 ≤ D ^ 2) (hstop : U2 ≤ (1 + ε) ^ 2 * L2) :
    Real.sqrt U2 ≤ (1 + ε) * D := by
  sorry

/-- Paper Theorem 5(e). -/
theorem balanced_block_sharp (δ : ℝ) :
    upperSquared (H := Unit) 0 (fun _ => 1) (fun _ => 1) = 4 ∧
    lowerSquared (H := Unit) 0 (fun _ => 1) (fun _ => 1) (fun _ => 1 - δ) = 4 - 2 * δ := by
  sorry

/-- Paper Proposition 6(a). -/
theorem rotated_cone_weak_dual {x y t leftDual μ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hLeftDual : 0 ≤ leftDual) (hμ : 0 ≤ μ)
    (ht : 0 ≤ t) (hcone : t ^ 2 ≤ x * y) (hdual : 1 ≤ 4 * leftDual * μ) :
    t ≤ leftDual * x + μ * y := by
  sorry

/-- Paper Proposition 6(b). -/
theorem dual_time_order {leftDual μ : ℝ} (hLeftDual : 0 ≤ leftDual) (hμ : 0 ≤ μ) :
    1 / (1 + 2 * leftDual) ≤ 2 * μ / (1 + 2 * μ) ↔ 1 ≤ 4 * leftDual * μ := by
  sorry

/-- Paper Proposition 6(c). -/
theorem dual_energy_identity {leftDual μ a b : ℝ} (hLeftDual : 0 ≤ leftDual) (hμ : 0 ≤ μ) :
    a ^ 2 / (1 / (1 + 2 * leftDual)) + b ^ 2 / (1 - 2 * μ / (1 + 2 * μ)) =
      a ^ 2 + b ^ 2 + 2 * (leftDual * a ^ 2 + μ * b ^ 2) := by
  sorry

end FlowBoundsChallenge
