module

public import LevelOneCover.Assembly

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool} {k : ℕ}

lemma Phylo.through (h : N.Phylo) :
    TestedThrough b N k ↔ Supplies b N k := by
  constructor
  · intro f T t m
    obtain ⟨_,s,r⟩ := f T (t.shows h) m
    exact s.align h (h.display t.display) t.display.leaves r
  intro f T d n
  obtain ⟨U,t,c⟩ := d.rep h
  obtain ⟨S,s,q,_⟩ := f _ t (by rwa [c.leaves])
  have start : Current T T.leaves T := ⟨d.1,d.2.1,rfl,Subset.rfl,rfl⟩
  exact ⟨S,s,(c.result start S).mp q⟩

lemma Width.controls (a : Width k N) (n : 1 ≤ k) :
    N.Phylo ∧ (Supplies b N k ↔ Cover b N) := by
  induction a generalizing b with
  | base h _ q => exact ⟨h,h.enough q⟩
  | join l r _ _ ih ig =>
    obtain ⟨h,g⟩ := ih (b := b)
    obtain ⟨p,z⟩ := ig (b := true)
    refine ⟨l.phylo h p,?_⟩
    rw [l.supply h p r n,l.cover h p r,g,z]

lemma Phylo.guide (h : N.Phylo) (s : Row b N (p::S)) (t : T.Phylo) (d : T.OneParent)
    (sub : T.leaves ⊆ N.leaves) (tiny : T.leaves.card ≤ 2) :
    ∃ q I, Row b N (q::I) ∧ (advance b T q).leaves ⊆ (advance b N q).leaves := by
  by_cases good : (advance b T p).leaves ⊆ (advance b N p).leaves
  · exact ⟨p,S,s,good⟩
  obtain ⟨x,m,k⟩ := not_subset.mp good
  obtain ⟨_,a⟩ := s.first
  have lx := t.sub b _ m
  have eq : x = p.1 := by_contra fun n => k (a.keep h (sub lx) n)
  subst x
  have no : p.2 ∉ T.leaves := by
    intro y
    have same : T.Together p := by
      refine ⟨a.ne,lx,y,?_⟩
      intro C q n
      obtain ⟨_,v,rfl⟩ := (mem_deck T.leaf_nodes).mp q
      have e : T.cluster T.leaves v = T.leaves :=
        eq_of_subset_of_card_le (filter_subset _ _) (tiny.trans n)
      rw [e]
      exact iff_of_true lx y
    obtain ⟨_,g⟩ := (t.together (b := b) d).mp same
    rw [t.drops d g] at m
    exact (mem_erase.mp m).1 rfl
  obtain ⟨u,v,f,g,c⟩ := a.bases
  rcases c with ⟨rfl,rfl⟩|⟨_,_,_,_,rfl⟩
  · have swap := h.interchange a.first a.second ((parents_unique.mp f _).mpr rfl)
      ((parents_unique.mp g _).mpr rfl)
    have row := s.rename h (Equiv.swap p.1 p.2)
    rw [swap] at row
    refine ⟨_,_,row,?_⟩
    intro z hz
    have q := t.sub b _ hz
    exact h.keep (sub q) (by simp [act]; exact ne_of_mem_of_not_mem q no)
  exfalso
  apply k
  rw [(a.moves h).1.leaves]
  exact trim_leaf_keep a.first fun e => ((parents_unique.mp f _).mpr rfl).not_leaf (e.symm ▸ a.first)

lemma Phylo.tiny (h : N.Phylo) (s : Row b N S) (t : T.Phylo) (d : T.OneParent)
    (sub : T.leaves ⊆ N.leaves) (tiny : T.leaves.card ≤ 2) : Aligned b N T := by
  induction N using (measure fun A : Network => A.arcs.card).wf.induction generalizing S T with
  | h N ih =>
    cases S with
    | nil =>
      refine s.align h t sub (t.small d ?_)
      have c := card_le_card sub
      rwa [empty_leaves (show N.arcs = ∅ from s.2.2),card_singleton] at c
    | cons p S =>
      obtain ⟨q,I,r,u⟩ := h.guide s t d sub tiny
      obtain ⟨_,a⟩ := r.first
      obtain ⟨O,o,w,d⟩ := ih _ (a.lt h) (h.play b q) (r.tail h) (t.play b q) (t.one_pick d b q) u
        ((card_le_card (t.sub b q)).trans tiny)
      exact ⟨q::O,o.cons h (a.changes h),w,d⟩

end
end Network
end LevelOneCover
