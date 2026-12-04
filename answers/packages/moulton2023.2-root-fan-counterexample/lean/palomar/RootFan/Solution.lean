module
public import RootFan.Results
public section

namespace RootFanChallenge
open RootFan

theorem rooted_fan_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 2 ∧ Bad N X ∧ BaseTree N X ∧ N.levelAtMost 2 :=
  RootFan.rooted_fan_counterexample

theorem tree_child_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 3 ∧ Bad N X ∧ TreeChild N ∧ N.levelAtMost 2 :=
  RootFan.tree_child_counterexample

theorem temporal_normal_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 5 ∧ Bad N X ∧ Normal N ∧ Temporal N ∧
      N.levelAtMost 2 :=
  RootFan.temporal_normal_counterexample

theorem one_taxon_converse (N : Network) (X : Taxa) (hr : N.root ∈ N.vertices)
    (hl : X.image N.leaf ⊆ N.vertices) (hn : X.card = 1)
    (hf : FanPlanar N X) : Terminal N X :=
  RootFan.one_taxon_converse N X hr hl hn hf

end RootFanChallenge
