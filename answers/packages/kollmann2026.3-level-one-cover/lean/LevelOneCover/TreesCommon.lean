module

public import LevelOneCover.Cherry

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

structure Restricts (N T : Network) : Prop where
  base : N.Tree
  tree : T.Tree
  inside : T.leaves ⊆ N.leaves
  equal : N.deck T.leaves = T.deck T.leaves

lemma Restricts.pick (d : N.Restricts T) (p : Pair)
    (sub : (T.pick p).leaves ⊆ (N.pick p).leaves) :
    (N.pick p).Restricts (T.pick p) := by
  refine ⟨d.base.pick p,d.tree.pick p,sub,?_⟩
  rw [d.tree.pick_deck p Subset.rfl,d.base.pick_deck p sub]
  exact deck_restrict (d.inside.trans N.leaf_nodes) T.leaf_nodes (d.tree.1.pick_subset p) d.equal

lemma Restricts.proceed (d : N.Restricts T) (f : N.E u x) (g : N.E u y)
    (a : x ∈ N.leaves) (b : y ∈ N.leaves) (n : x ≠ y)
    (direction : x ∈ T.leaves → y ∈ T.leaves) :
    (N.pick (x,y)).Restricts (T.pick (x,y)) := by
  apply d.pick
  intro z hz
  have m := d.tree.1.pick_subset _ hz
  refine d.base.1.pick_keep (d.inside m) ?_
  intro e
  change z = x at e
  subst z
  have c := fork_cluster d.base.1 f g a b n d.inside m (direction m)
  rw [d.equal] at c
  have ne := (d.tree.changes (x,y)).mpr ⟨n,c⟩
  rw [d.tree.drop_iff ne] at hz
  exact (mem_erase.mp hz).1 rfl

lemma Restricts.common (d : N.Restricts T) : CommonSurvives N T := by
  induction N using (measure fun B : Network => B.arcs.card).wf.induction generalizing T with
  | h N ih =>
    by_cases q : N.arcs = ∅
    · have single := d.inside
      rw [empty_leaves q] at single
      have e := d.tree.small ((card_le_card single).trans (by simp))
      obtain ⟨x,hx⟩ := d.tree.1.clean.leaves
      exact ⟨[],minimal_empty d.base.1 q,e,(empty_root q (d.inside hx)).trans (empty_root e hx).symm⟩
    have step {p : Pair} {e : Arc} (k : N.PickAt p e)
        (m : (N.pick p).Restricts (T.pick p)) : CommonSurvives N T := by
      obtain ⟨S,a,b,c⟩ := ih _ k.lt m
      exact ⟨p::S,a.cons d.base.1 k.changes,b,c⟩
    obtain ⟨u,x,y,n,f,g,a,b⟩ := d.base.bottom q
    by_cases hx : x ∈ T.leaves
    · exact step (cherry d.base.1 g f b a n.symm) (d.proceed g f b a n.symm (fun _ => hx))
    exact step (cherry d.base.1 f g a b n) (d.proceed f g a b n (fun e => (hx e).elim))

lemma Tree.restricts (t : N.Tree) (d : N.Displays T) : N.Restricts T := by
  obtain ⟨b,s,A,e,f⟩ := d
  have eq : A = N.arcs := by
    refine Subset.antisymm e.1 ?_
    intro a ha
    exact e.2.1 a ha (fun r => notMem_empty _ (t.2 ▸ (mem_ret.mpr ⟨E.right (N := N) ha,r⟩)))
  rw [eq] at f
  exact ⟨t,b,s,f⟩

lemma Restricts.finish (d : N.Restricts T) (e : N.leaves = T.leaves)
    (z : (N.reduce S).arcs = ∅) :
    (T.reduce S).arcs = ∅ ∧ (N.reduce S).root = (T.reduce S).root := by
  induction S generalizing N T with
  | nil =>
    rw [reduce_nil] at *
    have f := e.symm.trans (empty_leaves z)
    have h := d.tree.small (by rw [f];simp)
    exact ⟨h,(empty_root h (by rw [f];simp)).symm⟩
  | cons p S ih =>
    have same : N.pick p ≠ N ↔ T.pick p ≠ T := by
      rw [d.tree.changes,d.base.changes,e,d.equal]
    have f : (N.pick p).leaves = (T.pick p).leaves := by
      by_cases ne : N.pick p ≠ N
      · rw [d.tree.drop_iff (same.mp ne),d.base.drop_iff ne,e]
      rw [not_ne_iff.mp ne,not_ne_iff.mp (mt same.mpr ne),e]
    exact ih (d.pick p f.symm.subset) f z

lemma Restricts.transfer (d : N.Restricts T) (e : N.leaves = T.leaves)
    (a : CommonSurvives B N) : CommonSurvives B T := by
  obtain ⟨S,m,k,w⟩ := a
  obtain ⟨f,h⟩ := d.finish e k
  exact ⟨S,m,f,w.trans h⟩

lemma Displays.representative (d : N.Displays T) (h : N.Binary) :
    ∃ U, N.TreeDisplay U ∧ U.Restricts T ∧ U.leaves = T.leaves := by
  obtain ⟨U,j,e,q⟩ := d.rep h
  exact ⟨_,j,⟨j.tree h,d.1,e.symm.subset,q⟩,e⟩

lemma deck_small (h : N.Binary) (d : Y ⊆ N.leaves) (k : Y.card ≤ 2) :
    ∀ Z, Z ∈ N.deck Y ↔ Z.Nonempty ∧ Z ⊆ Y := by
  intro Z
  rw [mem_deck (d.trans N.leaf_nodes)]
  refine and_congr_right fun n => ?_
  constructor
  · rintro ⟨u,rfl⟩
    exact filter_subset _ _
  intro s
  by_cases e : Z = Y
  · refine ⟨N.root,?_⟩
    ext z
    rw [e,mem_cluster]
    exact and_iff_left_of_imp (fun m => h.reachable (N.leaf_nodes (d m)))
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s,e⟩)
  have pos := card_pos.mpr n
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show Z.card = 1 by omega)
  have hx := singleton_subset_iff.mp s
  refine ⟨x,?_⟩
  ext z
  rw [mem_cluster,mem_singleton]
  exact ⟨fun e => (leaf_stop (d hx) e.2).symm,by rintro rfl; exact ⟨hx,.refl⟩⟩

lemma small_restricts (b : N.Tree) (t : T.Tree) (s : T.leaves ⊆ N.leaves)
    (size : T.leaves.card ≤ 2) : N.Restricts T :=
  ⟨b,t,s,Finset.ext fun z => (deck_small b.1 s size z).trans
    (deck_small t.1 Subset.rfl size z).symm⟩

end
end Network
end LevelOneCover
