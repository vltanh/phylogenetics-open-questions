import Mathlib

set_option autoImplicit false

namespace BreakpointCenterChallenge

/-- none = accept; some [] = reject; otherwise explore children. -/
def run {N : Type*} (step : N → Option (List N)) : ℕ → N → Bool
  | 0, x => (step x).isNone
  | t + 1, x =>
      match step x with
      | none => true
      | some ys => ys.any (run step t)

theorem diff_triangle {E : Type*} [DecidableEq E] (A B C : Finset E) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by sorry

theorem branch_count {E : Type*} [DecidableEq E] (R Q A B : Finset E) (d : ℕ)
    (heq : R.card = Q.card) (hQR : (Q \ R).card ≤ 2 * d)
    (hA : A ⊆ Q \ R) (hB : B ⊆ R \ Q) :
    A.card + B.card ≤ 4 * d := by sorry

theorem conflict_branch {E : Type*} [DecidableEq E] (S F W : Finset E)
    (hF : F ⊆ W) (hS : ¬ S ⊆ W) :
    ∃ e ∈ S, e ∉ F ∧ e ∉ W := by sorry

theorem cycle_branch {E : Type*} [DecidableEq E] (G Z F Q W : Finset E)
    (L : E → Finset E) (hZ : Z ⊆ G) (hF : F ⊆ W)
    (hsub : ∀ z ∈ Z, L z ⊆ G)
    (hdis : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (L z) (L z'))
    (hmiss : ∀ z ∈ Z, ∃ e ∈ L z, e ∉ W)
    (hmore : ((G \ Z) ∩ Q).card < (W ∩ Q).card) :
    (∃ e ∈ W ∩ Q, e ∉ G) ∨
      (∃ z ∈ Z ∩ Q, ∃ e ∈ L z, e ∉ Q ∧ e ∉ F ∧ e ∉ W) := by sorry

theorem search_sound {N X : Type*} (step : N → Option (List N)) (good : X → Prop)
    (haccept : ∀ x, step x = none → ∃ w, good w) :
    ∀ t x, run step t x = true → ∃ w, good w := by sorry

theorem search_complete {N X : Type*} (step : N → Option (List N)) (good : X → Prop)
    (fits : X → N → Prop) (r : N → ℕ)
    (hchild : ∀ x w ys, good w → fits w x → step x = some ys →
      ∃ y ∈ ys, fits w y ∧ r y < r x) :
    ∀ t x w, good w → fits w x → r x ≤ t → run step t x = true := by sorry

end BreakpointCenterChallenge
