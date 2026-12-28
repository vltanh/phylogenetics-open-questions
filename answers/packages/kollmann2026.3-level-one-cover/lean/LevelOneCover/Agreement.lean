module

public import LevelOneCover.Tables

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma Restricts.skip (d : N.Restricts T) (p : Pair) : N.Restricts (T.pick p) := by
  have m := d.tree.1.pick_subset p
  refine ⟨d.base,d.tree.pick p,m.trans d.inside,?_⟩
  rw [d.tree.pick_deck p Subset.rfl]
  exact deck_restrict (d.inside.trans N.leaf_nodes) T.leaf_nodes m d.equal

lemma Restricts.limit (d : N.Restricts T) (t : M.Tree) (a : T.leaves ⊆ Y)
    (r : Y ⊆ N.leaves) (s : Y ⊆ M.leaves) (q : N.table Y = M.table Y) : M.Restricts T := by
  have i := r.trans N.leaf_nodes
  have j := s.trans M.leaf_nodes
  rw [table_eq i,table_eq j] at q
  exact ⟨t,d.tree,a.trans s,(deck_restrict j i a q.symm).trans d.equal⟩

lemma Restricts.cherry (d : N.Restricts T)
    (f : N.E u x) (g : N.E u y) (n : x ≠ y) (a : x ∈ T.leaves) (b : y ∈ T.leaves) :
    (T.pick (x,y)).leaves = T.leaves.erase x := by
  have c := fork_cluster d.base.1 f g (d.inside a) (d.inside b) n d.inside a b
  rw [d.equal] at c
  exact d.tree.drop_iff ((d.tree.changes _).mpr ⟨n,c⟩)

end
end Network

open Network

variable {N T : Network}

lemma CommonSurvives.to_hit (a : CommonSurvives N T) : CommonMinimal N T := by
  obtain ⟨S,⟨s,t,z⟩,q,_⟩ := a
  exact ⟨S,⟨s,z,q⟩,t⟩

end LevelOneCover
