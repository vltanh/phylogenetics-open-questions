module

public import TreeThresholds.Census

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation
open scoped Classical

namespace Census

variable {X V : Type*} [Fintype V] {G : Diagram X V}

lemma point_bound [Fintype X] [Fintype (Merge.Point G)] (r : G.Rooted)
    (b : G.Branches) :
    Fintype.card (Merge.Point G) + 2 * Fintype.card X ≤ 2 * Fintype.card V + 1 := by
  rw [formula (Merge.binary r b)]
  have sub : sites (Merge.graph G) ⊆ univ.image Merge.base := by
    intro a ha
    have h : a.slot = 0 := by
      by_contra! h
      exact (mem_filter.mp ha).2 (Merge.one_child a (Nat.pos_of_ne_zero h))
    exact mem_image.mpr ⟨a.node,mem_univ _,Merge.same rfl h.symm⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_univ] at h
  omega

lemma cover_limit [Fintype X] [DecidableEq X] {i : Input X} {μ : Profile X}
    {k : ℕ} (P : Plan i μ k) : Fintype.card P.active < 2 ^ Fintype.card X := by
  have h : ¬ Function.Surjective (Subtype.val : ↥P.active → Finset X) := by
    intro onto
    obtain ⟨s,hs⟩ := onto ∅
    exact (nonempty_good (P.valid s.property)).ne_empty hs
  rw [← Fintype.card_finset]
  exact Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective h

end Census

universe u
variable {X : Type u} [Fintype X] [DecidableEq X]

/-- `thm:binary` Incoming arc chains have one nonunary vertex per original subset. -/
theorem binary_size (i : Input X) (h : BoundedRealization i 2) :
    ∃ (V : Type u) (_ : Fintype V) (G : Diagram X V),
      Fintype.card V + 2 * Fintype.card X + 1 ≤ 2 * 2 ^ Fintype.card X ∧
        G.Binary ∧ G.Realizes i := by
  classical
  obtain ⟨μ,a,top⟩ := (branch_criterion i 2).mp h
  obtain ⟨P⟩ := has_plan a top
  let : Fintype (Merge.Point P.graph) := Fintype.ofFinite _
  have hb := branching P.plain P.degree
  refine ⟨Merge.Point P.graph,inferInstance,Merge.graph P.graph,?_,
    Merge.binary P.rooted hb,expand_realizes a (Merge.preserve P.certificate)⟩
  have step := Census.point_bound P.rooted hb
  have cap := Census.cover_limit P
  omega

/-- `thm:binary` The two-child cover test permits arbitrary reticulation depth. -/
theorem binary_criterion (i : Input X) :
    BinaryRealization i ↔ ∃ μ, Admissible i μ ∧ Good i μ 2 univ := by
  constructor
  · rintro ⟨_,_,G,hG,r⟩
    exact bounded_projection i 2 G hG.1 (binary_bound hG) r
  intro h
  obtain ⟨V,f,G,_,hb,r⟩ := binary_size i ((branch_criterion i 2).mpr h)
  exact ⟨V,inferInstance,G,hb,r⟩

end TreeThresholdsDraft.Proof
