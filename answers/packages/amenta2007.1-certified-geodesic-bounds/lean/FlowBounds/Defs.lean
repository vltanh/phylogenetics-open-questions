import Mathlib

/-!
# Definitions for incomplete-flow certificates in compatibility orthant spaces

These definitions are duplicated literally in the independent Palomar challenge.
No statement below assumes a geodesic lower bound. Paths are finite chains of
Euclidean line segments, each contained in one compatible orthant.
-/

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
