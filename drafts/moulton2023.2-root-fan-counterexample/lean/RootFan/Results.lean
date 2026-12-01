module
public import RootFan.Defs
public section
namespace RootFan

theorem rooted_fan_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 2 ∧ Bad N X ∧ BaseTree N X ∧ N.levelAtMost 2 := by
  sorry

theorem tree_child_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 3 ∧ Bad N X ∧ TreeChild N ∧ N.levelAtMost 2 := by
  sorry

theorem temporal_normal_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 5 ∧ Bad N X ∧ Normal N ∧ Temporal N ∧
      N.levelAtMost 2 := by
  sorry

theorem one_taxon_converse (N : Network) (X : Taxa) (hr : N.root ∈ N.vertices)
    (hl : X.image N.leaf ⊆ N.vertices) (hn : X.card = 1)
    (hf : FanPlanar N X) : Terminal N X := by
  sorry

end RootFan
