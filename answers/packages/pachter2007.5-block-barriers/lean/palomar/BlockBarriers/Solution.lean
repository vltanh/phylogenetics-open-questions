import BlockBarriers.Defs

set_option autoImplicit false

namespace BlockBarriersChallenge

open BlockBarriers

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
