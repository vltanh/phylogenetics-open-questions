module

public import TreeThresholds.TreeBuild
public import TreeThresholds.Height

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `thm:trees` Parent uniqueness and least clusters give the same realization test. -/
theorem tree_graph_iff (i : Input X) :
    TreeRealization i ↔ ∃ T : RankedTree X, SatisfiesTree i T := by
  classical
  constructor
  · rintro ⟨V,_,G,ht,_,r⟩
    let : Fintype V := Fintype.ofFinite _
    exact ⟨_,hierarchy_of_tree ht r⟩
  rintro ⟨T,h⟩
  exact ⟨Hierarchy.Node T,inferInstance,Hierarchy.graph T,Hierarchy.tree T,
    Hierarchy.full T,Hierarchy.realizes h⟩

/-- `thm:trees` The finite threshold test decides existence of a phylogenetic tree. -/
theorem saturation_trees [Nonempty X] (i : Input X) :
    TreeRealization i ↔ Safe i (Saturated i (Fintype.card X - 1)) := by
  exact (tree_graph_iff i).trans (tree_by_saturation i)

end TreeThresholdsDraft.Proof
