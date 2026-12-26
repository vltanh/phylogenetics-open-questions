module

public import TripletWidth.Defs

public section

namespace TripletWidth

open scoped BigOperators

theorem edge_count {N : Network} {X : Taxa} (legal : N.legal X) :
    N.arcs.card = N.vertices.card - 1 + (retics N).card := by
  sorry

theorem edge_card_bound_forces_tree {N : Network} {X : Taxa} (legal : N.legal X)
    (forestBound : N.arcs.card ≤ N.vertices.card - 1) :
    ∀ v ∈ N.vertices, (parents N.arcs v).card ≤ 1 := by
  sorry

theorem moral_bags_cover_raw {N : Network} {D : Bags} {width : Nat}
    (decomp : D.valid N true width) : D.valid N false width := by
  sorry

theorem edge_requires_positive_width {N : Network} {D : Bags} {moral : Bool}
    {width u v : Nat} (decomp : D.valid N moral width) (edge : N.edge moral u v) :
    1 ≤ width := by
  sorry

theorem nontrivial_network_requires_positive_width {N : Network} {X : Taxa}
    {D : Bags} {moral : Bool} {width : Nat} (leaves : 2 ≤ X.card)
    (legal : N.legal X) (decomp : D.valid N moral width) : 1 ≤ width := by
  sorry

end TripletWidth
