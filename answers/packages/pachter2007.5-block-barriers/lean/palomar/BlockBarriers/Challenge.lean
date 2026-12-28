import Mathlib

set_option autoImplicit false

namespace BlockBarriersChallenge

open scoped BigOperators

abbrev State {I : Type*} (V : I → Type*) := (i : I) → V i

noncomputable def total {I : Type*} [Fintype I] {V : I → Type*}
    (f : (i : I) → V i → ℝ) (x : State V) : ℝ :=
  ∑ i, f i (x i)

def Step {I : Type*} {V : I → Type*}
    (adj : (i : I) → V i → V i → Prop) (x y : State V) : Prop :=
  ∃ i, adj i (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

def AboveReach {X : Type*} (adj : X → X → Prop) (f : X → ℝ)
    (τ : ℝ) (x y : X) : Prop :=
  τ ≤ f x ∧
  Relation.ReflTransGen (fun a b => adj a b ∧ τ ≤ f a ∧ τ ≤ f b) x y

noncomputable def localFloor {I : Type*} [Fintype I] {V : I → Type*}
    (f : (i : I) → V i → ℝ) (τ : ℝ) (x : State V) (i : I) : ℝ :=
  τ - (total f x - f i (x i))

def LocalReach {I : Type*} [Fintype I] {V : I → Type*}
    (f : (i : I) → V i → ℝ) (adj : (i : I) → V i → V i → Prop)
    (τ : ℝ) (x : State V) (i : I) (y : V i) : Prop :=
  AboveReach (adj i) (f i) (localFloor f τ x i) (x i) y

def Stable {I : Type*} [Fintype I] {V : I → Type*}
    (f : (i : I) → V i → ℝ) (adj : (i : I) → V i → V i → Prop)
    (τ : ℝ) (x : State V) : Prop :=
  τ ≤ total f x ∧ ∀ i y, LocalReach f adj τ x i y → f i y ≤ f i (x i)

abbrev Display (I : Type*) := List (Finset (I × ℕ))

def restrictDisplay {I : Type*} [DecidableEq I] (rows : Finset I) (A : Display I) : Display I :=
  (A.map fun col => col.filter fun r => r.1 ∈ rows).filter fun col => decide col.Nonempty

def ValidDisplay {I : Type*} [DecidableEq I] (lengths : I → ℕ)
    (rows : Finset I) (A : Display I) : Prop :=
  (∀ col ∈ A, col.Nonempty ∧ ∀ a ∈ col, ∀ b ∈ col, a.1 = b.1 → a = b) ∧
  ∀ i, ((A.flatMap fun col => (col.filter fun r => r.1 = i).toList).map Prod.snd) =
    if i ∈ rows then List.range (lengths i) else []


noncomputable section

theorem glueDisplays {I : Type*} [DecidableEq I] (lengths : I → ℕ)
    (left right : Finset I) (A B : Display I) (hShare : (left ∩ right).card ≤ 1)
    (hA : ValidDisplay lengths left A) (hB : ValidDisplay lengths right B) :
    ∃ C, ValidDisplay lengths (left ∪ right) C ∧
      restrictDisplay left C = A ∧ restrictDisplay right C = B := by
  sorry

theorem localWalkLifts {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
    (f : (i : I) → V i → ℝ) (adj : (i : I) → V i → V i → Prop)
    (τ : ℝ) (x : State V) (i : I) (y : V i) (h : LocalReach f adj τ x i y) :
    AboveReach (Step adj) (total f) τ x (Function.update x i y) := by
  sorry

theorem reachableStable {I : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, Fintype (V i)]
    (f : (i : I) → V i → ℝ) (adj : (i : I) → V i → V i → Prop)
    (τ : ℝ) (x : State V) (hx : τ ≤ total f x) :
    ∃ u, AboveReach (Step adj) (total f) τ x u ∧ Stable f adj τ u := by
  sorry

theorem stableConfinement {I : Type*} [Fintype I] {V : I → Type*}
    (f : (i : I) → V i → ℝ) (adj : (i : I) → V i → V i → Prop)
    (τ : ℝ) (u y : State V) (hu : Stable f adj τ u)
    (hy : AboveReach (Step adj) (total f) τ u y) :
    ∀ i, LocalReach f adj τ u i (y i) := by
  sorry

theorem reachableMaximum {I : Type*} [Fintype I] {V : I → Type*}
    (f : (i : I) → V i → ℝ) (adj : (i : I) → V i → V i → Prop)
    (τ : ℝ) (x u y : State V) (hsym : ∀ i, Symmetric (adj i))
    (hu : Stable f adj τ u)
    (hxu : AboveReach (Step adj) (total f) τ x u)
    (hxy : AboveReach (Step adj) (total f) τ x y) :
    (∀ i, f i (y i) ≤ f i (u i)) ∧ total f y ≤ total f u := by
  sorry

theorem stableSignature {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
    (f : (i : I) → V i → ℝ) (adj : (i : I) → V i → V i → Prop)
    (τ : ℝ) (x y u v : State V) (hsym : ∀ i, Symmetric (adj i))
    (hu : Stable f adj τ u) (hv : Stable f adj τ v)
    (hxu : AboveReach (Step adj) (total f) τ x u)
    (hyv : AboveReach (Step adj) (total f) τ y v) :
    AboveReach (Step adj) (total f) τ x y ↔
      (∀ i, f i (u i) = f i (v i)) ∧ (∀ i, LocalReach f adj τ u i (v i)) := by
  sorry

end

end BlockBarriersChallenge
