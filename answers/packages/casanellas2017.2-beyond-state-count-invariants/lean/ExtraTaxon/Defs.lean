module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExtraTaxon

instance partitionFintype {α : Type*} [Fintype α] : Fintype (Setoid α) := by
  classical
  exact Fintype.ofInjective (fun P : Setoid α => P.r)
    (fun _ _ h => Setoid.ext fun x y =>
      Iff.of_eq (congrFun (congrFun h x) y))

abbrev State (k : ℕ) := Fin (k + 2)
abbrev Leaf (k : ℕ) := Option (State k)
abbrev Partition (k : ℕ) := Setoid (Leaf k)
abbrev Pattern (k : ℕ) := Leaf k → State k
abbrev Point (k : ℕ) := Pattern k → ℝ
abbrev Coefficients (k : ℕ) := Partition k → ℝ

/-- Each partition block independently receives a state of weight π. -/
def cluster {k : ℕ} (π : State k → ℝ) (P : Partition k)
    (χ : Pattern k) : ℝ := by
  classical
  exact if h : P ≤ Setoid.ker χ then
    ∏ B : Quotient P, π (Quotient.lift χ (fun _ _ hxy => h hxy) B)
  else 0

def assemble {k : ℕ} (π : State k → ℝ) (c : Coefficients k) : Point k :=
  fun χ => ∑ P, c P * cluster π P χ

def assembleMap {k : ℕ} (π : State k → ℝ) :
    Coefficients k →ₗ[ℝ] Point k where
  toFun := assemble π
  map_add' c d := by
    ext χ
    simp [assemble, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext χ
    simp [assemble, Finset.mul_sum, mul_assoc]

/-- Every state appears once, with the extra leaf repeating state `a`. -/
def duplicate {k : ℕ} (a : State k) : Pattern k :=
  fun i => i.getD a

def relabelled {k : ℕ} (a b : State k) : Pattern k :=
  (Equiv.swap a b) ∘ duplicate a

@[instance_reducible] def pairPartition {k : ℕ} (a : State k) : Partition k :=
  Setoid.ker (duplicate a)

/-- Label the blocks injectively when this is possible. -/
def representative {k : ℕ} (P : Partition k) : Pattern k := by
  classical
  exact if h : Nonempty (Quotient P ↪ State k) then
    fun x => h.some (Quotient.mk P x)
  else fun _ => 0

def contrast {k : ℕ} (π : State k → ℝ) (a b : State k) (X : Point k) : ℝ :=
  (X (duplicate a) - X (relabelled a b)) /
    ((π a - π b) * ∏ s, π s)

def contrastMap {k : ℕ} (π : State k → ℝ) (a b : State k) :
    Point k →ₗ[ℝ] ℝ :=
  (((π a - π b) * ∏ s, π s)⁻¹) •
    ((LinearMap.proj (duplicate a) : Point k →ₗ[ℝ] ℝ) - LinearMap.proj (relabelled a b))

set_option linter.defProp false in
@[instance_reducible] def refinementWF (k : ℕ) :
    WellFounded ((· < ·) : Partition k → Partition k → Prop) :=
  Finite.wellFounded_of_trans_of_irrefl _

def recoverStep {k : ℕ} (π : State k → ℝ) (a b : State k)
    (P : Partition k)
    (earlier : ∀ Q, Q < P → (Point k →ₗ[ℝ] ℝ)) : Point k →ₗ[ℝ] ℝ := by
  classical
  exact if P = ⊥ then contrastMap π a b else
    (cluster π P (representative P))⁻¹ •
      (LinearMap.proj (representative P) -
        ∑ Q : {Q : Partition k // Q < P},
          cluster π Q.val (representative P) • earlier Q.val Q.property)

/-- Descending block-count recursion, encoded by strict refinement. -/
def recoverCoordinate {k : ℕ} (π : State k → ℝ) (a b : State k) :
    Partition k → (Point k →ₗ[ℝ] ℝ) :=
  (refinementWF k).fix (recoverStep π a b)

def recoverMap {k : ℕ} (π : State k → ℝ) (a b : State k) :
    Point k →ₗ[ℝ] Coefficients k :=
  LinearMap.pi (recoverCoordinate π a b)

def recover {k : ℕ} (π : State k → ℝ) (a b : State k) (X : Point k) :
    Coefficients k := recoverMap π a b X

def residualMap {k : ℕ} (π : State k → ℝ) (a b : State k) :
    Point k →ₗ[ℝ] Point k :=
  LinearMap.id - (assembleMap π).comp (recoverMap π a b)

/-- All residual coordinates are explicit homogeneous linear forms. -/
def residual {k : ℕ} (π : State k → ℝ) (a b : State k) (X : Point k) :
    Point k := residualMap π a b X

def mixtureSpan {k : ℕ} (π : State k → ℝ) : Submodule ℝ (Point k) :=
  Submodule.span ℝ (Set.range (cluster π))

end ExtraTaxon
