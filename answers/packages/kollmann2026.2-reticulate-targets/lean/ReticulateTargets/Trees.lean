module

public import ReticulateTargets.Branches

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}
variable {p : Pair} {S : List Pair}

lemma Tree.fork (t : N.Tree) (hx : x ∈ N.nodes) (n : x ∉ N.leaves) :
    N.outDegree x = 2 := by
  have ne : N.outDegree x ≠ 0 := fun e => n (mem_leaf.mpr ⟨hx,e⟩)
  have r : N.inDegree x ≠ 2 := fun d =>
    notMem_empty _ (t.2 ▸ show x ∈ N.reticulations from mem_ret.mpr ⟨hx,d⟩)
  have := t.1.degrees hx
  omega

lemma Tree.bottom (t : N.Tree) (ne : N.arcs ≠ ∅) :
    ∃ v a b, a ≠ b ∧ N.E v a ∧ N.E v b ∧ a ∈ N.leaves ∧ b ∈ N.leaves := by
  obtain ⟨x,hx,n,f⟩ := t.1.bottom ne
  obtain ⟨u,w,g,p⟩ := out_two.mp (t.fork hx n)
  have a : N.E x u := mem_children.mp (by simp [p])
  have b : N.E x w := mem_children.mp (by simp [p])
  exact ⟨_,_,_,g,a,b,f _ a,f _ b⟩

lemma Tree.distinct (t : N.Tree) (ne : N.arcs ≠ ∅) :
    ∃ a ∈ N.leaves, ∃ b ∈ N.leaves, a ≠ b := by
  obtain ⟨_,_,_,hne,_,_,a,b⟩ := t.bottom ne
  exact ⟨_,a,_,b,hne⟩

lemma Binary.singleton (h : N.Binary) (hl : x ∈ N.leaves) : N.Display (tip x) := by
  obtain ⟨T,d,l,r⟩ := h.any_tree (singleton_subset_iff.mpr hl) (singleton_nonempty x)
  have a : T.Tree := ⟨d.binary h,r⟩
  have he : T.arcs = ∅ := by
    by_contra c
    obtain ⟨u,hu,v,hv,n⟩ := a.distinct c
    rw [l,mem_singleton] at hu hv
    exact n (hu.trans hv.symm)
  rwa [← empty_from_leaf he (show x ∈ T.leaves by simp [l])]

lemma Binary.pair (h : N.Binary) (hl : x ∈ N.leaves) (ne : N.arcs ≠ ∅)
    (tc : N.TreeChild) :
    ∃ T, N.Display T ∧ x ∈ T.leaves ∧ T.leaves.card = 2 ∧ T.arcs ≠ ∅ := by
  have large : ∃ y ∈ N.leaves, x ≠ y := by
    by_contra! small
    have hs : ∀ v ∈ N.nodes, N.Reaches v x := by
      intro v hv
      obtain ⟨y,hy,hp⟩ := h.clean.sink hv
      rw [small y hy];exact hp
    let A := N.nodes.filter fun a => N.outDegree a = 2
    obtain ⟨v,hv,q⟩ := h.clean.farthest (A := A)
      ⟨N.root,mem_filter.mpr ⟨root_mem _,h.root_two ne⟩⟩
    obtain ⟨hv,ho⟩ := mem_filter.mp hv
    obtain ⟨z,hz,hi⟩ := tc.2 v hv (by omega)
    have e := mem_children.mp hz
    have hlz : z ∈ N.leaves := by
      apply mem_leaf.mpr
      have no : N.outDegree z ≠ 2 := fun d => q _ (mem_filter.mpr ⟨e.right,d⟩) e.path
      exact ⟨e.right,by have := h.degrees e.right;omega⟩
    obtain ⟨u,n,k⟩ := other_child ho e
    rcases (hs u k.right).cases_tail with eq|⟨w,hw,f⟩
    · exact n ((small z hlz).symm.trans eq)
    have eq := (parents_unique.mp (parent_of_one hi e) _).mp
      (show N.E w z by rw [← small z hlz];exact f)
    exact h.clean.no_back k (eq ▸ hw)
  obtain ⟨y,hy,hn⟩ := large
  obtain ⟨T,d,l,_⟩ := h.any_tree (insert_subset hl (singleton_subset_iff.mpr hy))
    (insert_nonempty _ _)
  have c : T.leaves.card = 2 := by simp [l,hn]
  refine ⟨_ ,d,by simp [l],c,fun f => ?_⟩
  rw [empty_leaves f,card_singleton] at c
  contradiction

lemma cherry (h : N.Binary) (a : N.E v x) (b : N.E v y) (hx : x ∈ N.leaves)
    (hy : y ∈ N.leaves) (ne : x ≠ y) : N.PickAt (x,y) (v,x) :=
  ⟨ne,hx,hy,v,v,a.leaf_column h hx,b.leaf_column h hy,Or.inl ⟨rfl,rfl⟩⟩

lemma PickAt.ret (h : N.PickAt p e) (b : N.Binary) :
    (N.pick p).reticulations ⊆ N.reticulations.erase e.2 := by
  intro z hz
  have r := (h.moves b).1.ret_subset (h.loose b) hz
  have r' := (N.trim_below e).ret b r
  refine mem_erase.mpr ⟨?_,r'⟩
  intro eq
  have fi := (mem_ret.mp r).2
  have gi := (mem_ret.mp r').2
  rw [eq] at fi gi
  have step := h.edge
  obtain ⟨u,v⟩ := e
  change (N.trim (u,v)).inDegree v = 2 at fi
  rw [inDegree,trim_col,card_erase_of_mem (mem_parents.mpr step)] at fi
  change N.inDegree v - 1 = 2 at fi
  change N.inDegree v = 2 at gi
  omega

lemma Tree.pick (t : N.Tree) (p : Pair) : (N.pick p).Tree := by
  refine ⟨t.1.pick p,?_⟩
  rcases N.pick_cases p with eq|⟨e,k⟩
  · rw [eq,t.2]
  exact subset_empty.mp (by simpa [t.2] using k.ret t.1)

lemma Tree.drop (t : N.Tree) (k : N.PickAt p e) : p.1 ∉ (N.pick p).leaves := by
  have f := k.edge
  rcases (k.legal t.1).2 with ⟨lf,hf⟩|r
  · rw [← hf,(k.moves t.1).1.leaves]
    exact fun l => trim_leaf_drop t.1 f lf (mem_leaf.mp l).1
  exact (notMem_empty _ (t.2 ▸ show e.2 ∈ N.reticulations from mem_ret.mpr ⟨f.right,r⟩)).elim

lemma Tree.tc (t : N.Tree) (m : MinimalReduction N S) : TreeChildSequence S := by
  induction S generalizing N with
  | nil => trivial
  | cons p S ih =>
    obtain ⟨_,k⟩ := m.first
    have z := m.tail t.1
    rw [TreeChildSequence]
    exact ⟨fun q h e => t.drop k (e ▸ (z.label h).2.2),ih (t.pick p) z⟩

lemma Tree.row (t : N.Tree) (x : ℕ) :
    ∃ S, MinimalReduction N S ∧ ∀ p ∈ S, p.2 ≠ x := by
  induction N using (measure fun A : Network => A.arcs.card).wf.induction with
  | h N ih =>
    by_cases ne : N.arcs = ∅
    · exact ⟨[],minimal_empty t.1 ne,by simp⟩
    obtain ⟨v,a,b,g,f,k,ha,hb⟩ := t.bottom ne
    have step {p : Pair} {e : Arc} (hp : N.PickAt p e) (hn : p.2 ≠ x) :
        ∃ S, MinimalReduction N S ∧ ∀ p ∈ S, p.2 ≠ x := by
      obtain ⟨S,z,d⟩ := ih _ hp.lt (t.pick p)
      exact ⟨p::S,z.cons t.1 hp.changes,by simpa using And.intro hn d⟩
    by_cases eq : b = x
    · subst b
      exact step (cherry t.1 k f hb ha g.symm) g
    exact step (cherry t.1 f k ha hb g) eq

end
end Network
end ReticulateTargets
