module

public import LevelOneTriples.WAnchors

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Taxon Finset Witness Witness.Frame Witness.N

/-- `thm:hard` -/
theorem network_witness (O : Finset Taxon) (c : Taxon → Bool) (h : Auxiliary O c) :
    ∃ G, Binary G ({Taxon.a, Taxon.b, Taxon.bottom, Taxon.sentinel} ∪ O) ∧ Normal G ∧
      OneReticulation G ∧ (∀ q ∈ anchorRequired, Displays G q) ∧
      (∀ q ∈ anchorForbidden, ¬ Displays G q) ∧
      (∀ x ∈ O, ∀ q ∈ onArms x, ¬ Displays G q) ∧ Ordered G O c := by
  obtain ⟨D,A⟩ := arrange O c h
  let F : Frame := ⟨D,true,0,fun _ => rfl⟩
  have a : Arranged F.toOrderData O c := A
  have hs : F.Sound := ⟨O,c,a⟩
  have hn : F.net = true := rfl
  have lab : F.labels O = {Taxon.a,Taxon.b,Taxon.bottom,Taxon.sentinel} ∪ O := by
    ext t
    simp [labels,F]
    tauto
  obtain ⟨⟨i,hi,ex⟩,⟨j,hj,ey⟩⟩ := anchor_indices h a
  refine ⟨F.graph,lab ▸ Frame.binary a hn,normal hs hn,unique_hybrid hs hn,
    required hs hn hi hj ex ey,?_,?_,ordered a⟩
  · intro q hq
    simp only [anchorForbidden,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact opposite hs (Z := bot) hi hj hn ex ey rfl
    · exact bottom_right hs hn hi hj ex ey
    · exact bottom_right hs hn hj hi ey ex
  · intro x hx q hq
    obtain ⟨l,hl,ez⟩ := locate a (mem_union_right _ hx)
    simp only [onArms,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact opposite hs (Z := tip (c x) l) hi hj hl ex ey (congrArg Vertex.leaf ez)
    · exact bottom_right hs hn hi hl ex ez
    · exact bottom_right hs hn hj hl ey ez
    · exact bottom_left hs hn hl hi ez ex

/-- `thm:degree` -/
theorem tree_witness (degree : ℕ) (hd : 2 ≤ degree) (O : Finset Taxon)
    (c : Taxon → Bool) (h : Auxiliary O c) :
    ∃ G, DegreeBoundedTree G (treeAnchors degree ∪ O) degree ∧
      (∀ x ∈ treeAnchors degree, ∀ y ∈ treeAnchors degree,
        ∀ z ∈ treeAnchors degree ∪ O, ¬ Displays G ⟨x,y,z⟩) ∧
      (∀ i < degree - 2, ∀ x ∈ O, ¬ Displays G ⟨.dummy i,x,.a⟩) ∧ Ordered G O c := by
  obtain ⟨D,A⟩ := arrange O c h
  let F : Frame := ⟨D,false,degree-2,by simp⟩
  have a : Arranged F.toOrderData O c := A
  have hn : F.net = false := rfl
  have lab : F.labels O = treeAnchors degree ∪ O := by
    simp [labels,treeAnchors,F,union_comm O]
  have ht := Frame.tree a hn
  rw [lab,show F.extra+2 = degree from Nat.sub_add_cancel hd] at ht
  obtain ⟨hx,hy⟩ := tree_exclusions h a hn degree rfl
  exact ⟨F.graph,ht,hx,hy,ordered a⟩

end LevelOneTriples
