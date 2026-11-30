import BreakpointCenter.Defs

namespace BreakpointCenter

theorem distance_identity {α : Type*} [DecidableEq α] (A I C : Finset α)
    (h : A.card = I.card) :
    distance I C + ((A \ C) ∩ (A \ I)).card + ((I \ A) ∩ (C \ A)).card =
      distance A I + distance A C := by sorry

theorem missing_edit {α : Type*} [DecidableEq α] (S W H : Finset α) (b : ℕ)
    (hS : (S ∩ H).card < b) (hW : b ≤ (W ∩ H).card) :
    ∃ x ∈ H, x ∈ W ∧ x ∉ S := by sorry

theorem terminal_bound (b t u k d s w : ℕ)
    (hid : d + w = b + u) (hu : u ≤ t)
    (hs : b + t ≤ k + s) (hsub : s ≤ w) : d ≤ k := by sorry

theorem search_sound {α : Type*} [DecidableEq α] (cs : List (Constraint α))
    (valid : Finset α → Prop) (fuel : ℕ) (S : Finset α)
    (h : Search cs valid fuel S) :
    ∃ W, S ⊆ W ∧ valid W ∧ Good cs W := by sorry

theorem search_complete {α : Type*} [DecidableEq α] (cs : List (Constraint α))
    (valid : Finset α → Prop) (fuel : ℕ) (S W : Finset α)
    (hsub : S ⊆ W) (hv : valid W) (hg : Good cs W)
    (hb : W.card ≤ S.card + fuel) : Search cs valid fuel S := by sorry

theorem canonical_layout {g : Type*} (count len : g → ℕ) (t : ℕ)
    (h : Layout count len) (bound : ∀ i, count i ≤ t) :
    ShortLayout count len t := by sorry

theorem completion_iff {g Q : Type*} (len : g → ℕ) (validSig : (g → ℕ) → Q → Prop)
    (t : ℕ) : Completion len validSig t ↔ ShortCompletion len validSig t := by sorry

end BreakpointCenter
