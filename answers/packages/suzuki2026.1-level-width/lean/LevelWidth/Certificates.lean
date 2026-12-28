module

public import LevelWidth.Witness
public import LevelWidth.Profiles

set_option autoImplicit false

@[expose] public section

namespace LevelWidthProof

open LevelWidth

theorem root_threshold {V : Type} [Finite V] (G : View V) (k : ℕ) :
    AtMost G k ↔ ∀ W : Set V, (∀ v ∈ W, G.retic v) →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ U : Set V, Solid G.edge U ∧ x ∈ U ∧ y ∈ U) →
        Nat.card (↥W) ≤ k := by
  constructor
  · intro low W retic pairs
    obtain ⟨U,hU,sub⟩ := (common_block _ _).mpr pairs
    let incl : ↥W → {v : V // G.retic v ∧ v ∈ U} :=
      fun v => ⟨v.val,retic _ v.property,sub v.property⟩
    have inj : Function.Injective incl := fun _ _ eq => by
      have same := congrArg Subtype.val eq
      exact Subtype.ext same
    exact (Nat.card_le_card_of_injective incl inj).trans (low _ hU)
  · intro low U hU
    let W := {v | G.retic v ∧ v ∈ U}
    exact low W (fun _ h => h.1) ((common_block _ _).mp ⟨U,hU,fun _ h => h.2⟩)

theorem forced_stage {V : Type} (kept : V → V → Prop) (u v : V)
    (p q r : Bool → V) (apart : r false ≠ r true)
    (required : ∀ i, Arc kept u (p i) ∧ Arc kept (p i) (q i) ∧ Arc kept (r i) v)
    (parent : ∀ i, Arc kept (p i) (r i) ∨ Arc kept (q i) (r i)) :
    (∀ i, GadgetRoute kept u (p i) (q i) (r i) v) ∧
    ∃ a b, a ≠ b ∧ kept a v ∧ kept b v := by
  refine ⟨fun i => ?_,r false,r true,apart,(required false).2.2,(required true).2.2⟩
  exact gadget_forces_route _ _ _ _ _ _ (required i).1 (required i).2.1
    (required i).2.2 (parent i)

end LevelWidthProof
