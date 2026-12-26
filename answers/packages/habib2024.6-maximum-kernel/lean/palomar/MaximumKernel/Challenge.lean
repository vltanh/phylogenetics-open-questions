import Mathlib

/-! Literal cluster and edge-split representations; the empty cluster is retained
as a harmless sentinel. All restrictions are intersections of actual clusters. -/
set_option autoImplicit false

namespace MaximumKernelChallenge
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

end MaximumKernelChallenge

namespace MaximumKernelChallenge
open Finset
open scoped BigOperators
variable {α I : Type*} [DecidableEq α] [Fintype I]

theorem hierarchy_rootOn {U X : Finset α} {H : Family α}
    (hH : Hierarchy U H) (hX : X ⊆ U) {a : α} (ha : a ∈ U) (haX : a ∉ X) :
    Hierarchy X (rootOn U H a X) := by
  sorry

theorem cutTrace_eq_iff_trace_rootOn {U S : Finset α} {H K : Family α} {a : α}
    (hH : Hierarchy U H) (hK : Hierarchy U K) (hS : S ⊆ U) (ha : a ∈ S) :
    cutTrace U H S = cutTrace U K S ↔
      trace (rootOn U H a (U \ {a})) (S \ {a}) =
        trace (rootOn U K a (U \ {a})) (S \ {a}) := by
  sorry

theorem outgroup_roundtrip {U S : Finset α} {H : Family α} {a : α}
    (hH : Hierarchy U H) (hS : S ⊆ U) (ha : a ∈ S) :
    cutTrace U
      (join U (rootOn U H a (U \ {a})) (trace H {a})) S = cutTrace U H S := by
  sorry

theorem common_anchor (A : Finset α) (D : I → Finset α) (h : loss D < A.card) :
    ∃ a ∈ A, ∀ i, a ∉ D i := by
  sorry

theorem pad_feasible {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q : ℕ} (hq : q ≤ A.card) {D : I → Finset α} (hD : RootFeasible X P D) :
    KernelFeasible (X ∪ A) (fun i => join (X ∪ A) (P i) K) q D := by
  sorry

theorem decode_feasible {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q : ℕ} {D : I → Finset α}
    (hD : KernelFeasible (X ∪ A) (fun i => join (X ∪ A) (P i) K) q D)
    (hb : loss D < A.card) :
    RootFeasible X P (fun i => D i ∩ X) ∧ loss (fun i => D i ∩ X) ≤ loss D := by
  sorry

theorem budget_equivalence {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q b : ℕ} (hq : q ≤ A.card) (hb : b < A.card) :
    KernelBudget (X ∪ A) (fun i => join (X ∪ A) (P i) K) q b ↔ RootBudget X P b := by
  sorry

theorem optimum_preserved {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q m : ℕ} (hq : q ≤ A.card) (hm : m < A.card) (ho : RootOptimum X P m) :
    KernelOptimum (X ∪ A) (fun i => join (X ∪ A) (P i) K) q m := by
  sorry

theorem optimal_projection_exact {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q m : ℕ} (hm : m < A.card) (ho : RootOptimum X P m) {D : I → Finset α}
    (hD : KernelFeasible (X ∪ A) (fun i => join (X ∪ A) (P i) K) q D)
    (hcost : loss D = m) :
    RootFeasible X P (fun i => D i ∩ X) ∧ loss (fun i => D i ∩ X) = m := by
  sorry

theorem retained_plus_loss {U : Finset α} {D : I → Finset α}
    (hD : ∀ i, D i ⊆ U) :
    (∑ i, (U \ D i).card) + loss D = Fintype.card I * U.card := by
  sorry

theorem universal_root_bound [Nonempty I] {X : Finset α} {P : I → Family α}
    (hP : ∀ i, Hierarchy X (P i)) : RootBudget X P (Fintype.card I * X.card) := by
  sorry

theorem common_root_budget [Nonempty I] {U : Finset α} {P : I → Family α}
    (hP : ∀ i, Hierarchy U (P i)) {q b : ℕ}
    (hb : b < U.card) (hq : q + b ≤ U.card) :
    KernelBudget U P q b ↔
      ∃ a ∈ U, RootBudget (U \ {a}) (rootedAtProfile U P a) b := by
  sorry

end MaximumKernelChallenge
