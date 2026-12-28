module

public import AnchoredHybrids.Colors

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {X : Type*} [Fintype X]

/-- `thm:hard` -/
theorem color_witness (E : X → X → Prop) (k : ℕ) (f : X → Fin k)
    (hf : ∀ x y, E x y → f x ≠ f y) :
    ∃ (n : ℕ) (g : DAG (Fin n)) (leaf : LeafLabel (ColorRow X) X ↪ Fin n),
      Rooted g ∧ Realizes (Demands (colorSpec E)) g leaf ∧
        HybridCount g = (univ.image f).card ∧ Level g = (univ.image f).card := by
  classical
  let m := classSet f ∘ f
  have hm : Completes (colorSpec E) m := class_completion f hf
  have hn : Nonempty (LeafLabel (ColorRow X) X) := ⟨anchor .left false⟩
  obtain ⟨n,g,leaf,hr,h,hg,hb⟩ := completion_upper _ discrete_rows m hm hn
  obtain ⟨eq,eq'⟩ := color_cost E m hm
  have hsize : (univ.image m).card = (univ.image f).card := by
    dsimp [m]
    rw [← image_image]
    apply card_image_iff.mpr
    intro a ha b _ he
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    have hmem : ColorRow.vertex x ∈ classSet f (f x) := by simp [classSet]
    rw [he] at hmem
    simpa [classSet] using hmem
  exact ⟨n,g,leaf,hr,h,hg.trans (eq.trans hsize),hb.trans (eq'.trans hsize)⟩

/-- `thm:hard` -/
theorem coloring_reduction (E : X → X → Prop) (k : ℕ) (network perBlock tuple : Bool) :
    Colorable E k ↔ Budget (Demands (colorSpec E))
      (fun p q => tuple = true ∧ p = rowKey .left ∧ q = rowKey .right)
      network perBlock k := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨n,g,leaf,hr,h,hg,hb⟩ := color_witness E k f hf
    refine ⟨n,g,leaf,fun _ => hr,⟨h,?_⟩,?_⟩
    · rintro _ _ ⟨_,rfl,rfl⟩
      obtain ⟨u,hu⟩ := marked h
      refine ⟨u .left,u .right,label_lca.mpr (hu _),label_lca.mpr (hu _),?_,?_⟩
      · intro e
        cases forced_incmp h hu e
      intro e
      cases forced_incmp h hu e
    rw [hb,hg,ite_self]
    exact le_trans (card_le_univ _) (Fintype.card_fin k).le
  rintro ⟨_,g,leaf,_,h,hk⟩
  obtain ⟨m,hc,hg,hb⟩ := completion_lower _ discrete_rows g leaf h.1
  obtain ⟨eq,eq'⟩ := color_cost E m hc
  apply (color_completion E k).mpr
  refine ⟨m,hc,?_⟩
  rw [eq] at hg
  rw [eq'] at hb
  exact le_trans (by split <;> assumption) hk

end Proof

end AnchoredHybridsDraft
