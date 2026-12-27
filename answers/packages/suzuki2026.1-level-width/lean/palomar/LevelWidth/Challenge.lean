module

public import LevelWidth.ProfileDefs
public import LevelWidth.PackingDefs
public import LevelWidth.WidthDefs

set_option autoImplicit false

@[expose] public section

namespace LevelWidthChallenge
open LevelWidth

theorem cap_join (k a b : ℕ) : cap k (cap k a + cap k b) = cap k (a + b) := by
  sorry

theorem cap_choice (k a b : ℕ) : max (cap k a) (cap k b) = cap k (max a b) := by
  sorry

theorem rounded_join_bound (x y x' y' factor bucket : ℝ) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (largeFactor : 1 ≤ factor) (largeBucket : 1 ≤ bucket)
    (xBound : x ≤ x' ∧ x' ≤ factor * x)
    (yBound : y ≤ y' ∧ y' ≤ factor * y)
    (rounded : ℝ) (roundedBound : x' + y' ≤ rounded ∧ rounded ≤ bucket * (x' + y')) :
    x + y ≤ rounded ∧ rounded ≤ (bucket * factor) * (x + y) := by
  sorry

theorem gadget_forces_route {V : Type*} (kept : V → V → Prop) (u p q r v : V)
    (enter : Arc kept u p) (mid : Arc kept p q) (exit : Arc kept r v)
    (hasParent : Arc kept p r ∨ Arc kept q r) :
    GadgetRoute kept u p q r v := by
  sorry

theorem common_block {V : Type} (E : V → V → Prop) (W : Set V) :
    (∃ U : Set V, Solid E U ∧ W ⊆ U) ↔
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ U : Set V, Solid E U ∧ x ∈ U ∧ y ∈ U := by
  sorry

theorem cap_exact (k : ℕ) (t : CountTerm) :
    t.capped k = cap k t.exactCount ∧ (t.capped k ≤ k ↔ t.exactCount ≤ k) := by
  sorry

theorem rounded_term (r : ℝ → ℝ) (b : ℝ) (hb : 1 ≤ b)
    (rounds : ∀ x, 0 ≤ x → x ≤ r x ∧ r x ≤ b * x) (t : CountTerm)
    (d : ℕ) (height : t.depth ≤ d) :
    (t.exactCount : ℝ) ≤ t.rounded r ∧ t.rounded r ≤ b ^ d * (t.exactCount : ℝ) := by
  sorry

theorem scale_bound (x eps : ℝ) (d : ℕ) (hx : 0 ≤ x) (he : eps ≤ 1)
    (budget : 2 * d * x ≤ eps) : (1 + x) ^ d ≤ 1 + eps := by
  sorry

theorem selected_bound {I : Type} (t : I → CountTerm) (r : ℝ → ℝ) (b eps : ℝ)
    (hb : 1 ≤ b) (rounds : ∀ x, 0 ≤ x → x ≤ r x ∧ r x ≤ b * x)
    (d : ℕ) (height : ∀ i, (t i).depth ≤ d) (factor : b ^ d ≤ 1 + eps)
    (a : I) (selected : ∀ i, (t a).rounded r ≤ (t i).rounded r) :
    ∀ i, ((t a).exactCount : ℝ) ≤ (1 + eps) * ((t i).exactCount : ℝ) := by
  sorry

theorem cycle_solid {V : Type} {E : V → V → Prop} {a b : V} {S : Set V}
    (path : Thread E a b S) (edge : E a b) : Solid E S := by
  sorry

theorem route_load {V J B : Type} [Finite V] [Fintype J] {weight : J → ℕ}
    {f : J → B} {G : View V} {k : ℕ} (r : Routing G weight f)
    (low : AtMost G k) : Fits weight f k := by
  sorry

theorem lift_level {V J B : Type} [Finite V] [Fintype J] {weight : J → ℕ}
    {f : J → B} {G : View V} {k : ℕ} (r : Lift G weight f)
    (fit : Fits weight f k) : AtMost G k := by
  sorry

theorem packing_threshold {V J B : Type} [Finite V] [Fintype J]
    (inputs : View V → Prop) (weight : J → ℕ) (k : ℕ)
    (trace : ∀ G, inputs G → ∃ f : J → B, Nonempty (Routing G weight f))
    (build : ∀ f : J → B, ∃ G, inputs G ∧ Nonempty (Lift G weight f)) :
    (∃ G, inputs G ∧ AtMost G k) ↔ ∃ f : J → B, Fits weight f k := by
  sorry

theorem cutwidth_trace (extra : ℕ) (sizes : List ℕ) :
    Bounded (2 * (extra + 2) + 4) 0 0 (schedule extra sizes) := by
  sorry

theorem root_threshold {V : Type} [Finite V] (G : View V) (k : ℕ) :
    AtMost G k ↔ ∀ W : Set V, (∀ v ∈ W, G.retic v) →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ U : Set V, Solid G.edge U ∧ x ∈ U ∧ y ∈ U) →
        Nat.card (↥W) ≤ k := by
  sorry

theorem forced_stage {V : Type} (kept : V → V → Prop) (u v : V)
    (p q r : Bool → V) (apart : r false ≠ r true)
    (required : ∀ i, Arc kept u (p i) ∧ Arc kept (p i) (q i) ∧ Arc kept (r i) v)
    (parent : ∀ i, Arc kept (p i) (r i) ∨ Arc kept (q i) (r i)) :
    (∀ i, GadgetRoute kept u (p i) (q i) (r i) v) ∧
    ∃ a b, a ≠ b ∧ kept a v ∧ kept b v := by
  sorry

end LevelWidthChallenge
