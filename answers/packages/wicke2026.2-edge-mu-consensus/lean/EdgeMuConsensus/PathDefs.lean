module

public import EdgeMuConsensus.SearchDefs

set_option autoImplicit false

@[expose] public section

namespace EdgeMuConsensusDraft

open Finset
open scoped Classical

/-- A ranked tree-child graph with labelled terminal vertices. Unary
vertices are reticulations. A chosen tree child has one parent. -/
structure PathGraph (V X : Type*) where
  child : V → Finset V
  count : V → Vec X
  rank : V → ℕ
  below (x y : V) : y ∈ child x → rank y < rank x
  labels (x : V) : child x = ∅ →
    ∃ i, 0 < count x i ∧ ∀ y, child y = ∅ → 0 < count y i → y = x
  recursion (x : V) : (child x).Nonempty → ∀ i, count x i = ∑ y ∈ child x, count y i
  treeChild (x : V) : (child x).Nonempty →
    ∃ y ∈ child x, (child y).card ≠ 1 ∧ (∀ z, y ∈ child z → z = x)

def above {V X : Type*} (G : PathGraph V X) :=
  Relation.ReflTransGen (fun x y => y ∈ G.child x)

end EdgeMuConsensusDraft
