import Mathlib

/-! Literal cluster and edge-split representations; the empty cluster is retained
as a harmless sentinel. All restrictions are intersections of actual clusters. -/
set_option autoImplicit false

namespace MaximumKernel
open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Set (Finset α)

def Laminar (C D : Finset α) : Prop :=
  Disjoint C D ∨ C ⊆ D ∨ D ⊆ C

structure Hierarchy (X : Finset α) (H : Family α) : Prop where
  supported : ∀ C ∈ H, C ⊆ X
  empty_mem : (∅ : Finset α) ∈ H
  full_mem : X ∈ H
  singleton_mem : ∀ x ∈ X, ({x} : Finset α) ∈ H
  laminar : ∀ C ∈ H, ∀ D ∈ H, Laminar C D

def trace (H : Family α) (S : Finset α) : Family α :=
  {C | ∃ B ∈ H, B ∩ S = C}

def cuts (U : Finset α) (H : Family α) : Family α :=
  {C | C ∈ H ∨ ∃ B ∈ H, U \ B = C}

def cutTrace (U : Finset α) (H : Family α) (S : Finset α) : Family α :=
  trace (cuts U H) S

def join (U : Finset α) (H K : Family α) : Family α :=
  {C | C ∈ H ∨ C ∈ K ∨ C = U}

/-- Orient every edge split away from `a`, then restrict to the original taxa. -/
def rootOn (U : Finset α) (H : Family α) (a : α) (X : Finset α) : Family α :=
  trace {C | C ∈ cuts U H ∧ a ∉ C} X

variable {I : Type*} [Fintype I]

def loss (D : I → Finset α) : ℕ := ∑ i, (D i).card

def RootFeasible (X : Finset α) (P : I → Family α) (D : I → Finset α) : Prop :=
  (∀ i, D i ⊆ X) ∧ ∃ H, Hierarchy X H ∧
    ∀ i, trace H (X \ D i) = trace (P i) (X \ D i)

def KernelFeasible (U : Finset α) (P : I → Family α) (q : ℕ)
    (D : I → Finset α) : Prop :=
  (∀ i, D i ⊆ U) ∧ (∀ i, q ≤ (U \ D i).card) ∧
    ∃ H, Hierarchy U H ∧
      ∀ i, cutTrace U H (U \ D i) = cutTrace U (P i) (U \ D i)

def RootBudget (X : Finset α) (P : I → Family α) (b : ℕ) : Prop :=
  ∃ D, RootFeasible X P D ∧ loss D ≤ b

def rootedAtProfile (U : Finset α) (P : I → Family α) (a : α) : I → Family α :=
  fun i => rootOn U (P i) a (U \ {a})

def KernelBudget (U : Finset α) (P : I → Family α) (q b : ℕ) : Prop :=
  ∃ D, KernelFeasible U P q D ∧ loss D ≤ b

def RootOptimum (X : Finset α) (P : I → Family α) (m : ℕ) : Prop :=
  RootBudget X P m ∧ ∀ b, RootBudget X P b → m ≤ b

def KernelOptimum (U : Finset α) (P : I → Family α) (q m : ℕ) : Prop :=
  KernelBudget U P q m ∧ ∀ b, KernelBudget U P q b → m ≤ b

end MaximumKernel
