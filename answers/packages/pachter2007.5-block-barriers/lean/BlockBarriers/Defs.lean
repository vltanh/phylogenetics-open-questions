import Mathlib

set_option autoImplicit false

namespace BlockBarriers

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

end BlockBarriers
