module

public import LevelOneCover.Witness

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma guide_first (h : N.Binary) (s : MinimalReduction N (p::S)) (t : T.Tree)
    (sub : T.leaves ⊆ N.leaves) (tiny : T.leaves.card ≤ 2) :
    ∃ q I, MinimalReduction N (q::I) ∧ (T.pick q).leaves ⊆ (N.pick q).leaves := by
  by_cases good : (T.pick p).leaves ⊆ (N.pick p).leaves
  · exact ⟨p,S,s,good⟩
  obtain ⟨x,m,k⟩ := not_subset.mp good
  obtain ⟨_,a⟩ := s.first
  have lx := t.1.pick_subset _ m
  have eq : x = p.1 := by_contra fun n => k (a.keep h (sub lx) n)
  subst x
  have no : p.2 ∉ T.leaves := by
    intro y
    have d := (deck_small t.1 Subset.rfl tiny {p.1,p.2}).mpr
      ⟨insert_nonempty _ _,insert_subset lx (singleton_subset_iff.mpr y)⟩
    rw [t.drop_iff ((t.changes p).mpr ⟨a.ne,d⟩)] at m
    exact (mem_erase.mp m).1 rfl
  obtain ⟨u,v,f,g,c⟩ := a.bases
  rcases c with ⟨rfl,rfl⟩|⟨_,r,_,rfl⟩
  · have swap := interchange h a.first a.second ((parents_unique.mp f _).mpr rfl)
      ((parents_unique.mp g _).mpr rfl)
    have row := s.rename h (Equiv.swap p.1 p.2)
    rw [swap] at row
    refine ⟨_,_,row,?_⟩
    intro z hz
    have q := t.1.pick_subset _ hz
    exact h.pick_keep (sub q) (by simp [act]; exact ne_of_mem_of_not_mem q no)
  exfalso
  apply k
  rw [(a.moves h).1.leaves]
  exact trim_leaf_keep a.first fun e => ((parents_unique.mp f _).mpr rfl).not_leaf (e.symm ▸ a.first)

lemma guide_small (h : N.Binary) (s : MinimalReduction N S) (t : T.Tree)
    (sub : T.leaves ⊆ N.leaves) (tiny : T.leaves.card ≤ 2) : CommonSurvives N T := by
  induction N using (measure fun A : Network => A.arcs.card).wf.induction generalizing S T with
  | h N ih =>
    cases S with
    | nil =>
      refine survive_finish h t.1 sub s (t.small ?_)
      have c := card_le_card sub
      rwa [empty_leaves (show N.arcs = ∅ from s.2.2),card_singleton] at c
    | cons p S =>
      obtain ⟨q,I,r,u⟩ := guide_first h s t sub tiny
      obtain ⟨_,a⟩ := r.first
      obtain ⟨O,o,w,d⟩ := ih _ a.lt (h.pick q) (r.tail h) (t.pick q) u
        ((card_le_card (t.1.pick_subset q)).trans tiny)
      exact ⟨q::O,o.cons h a.changes,w,d⟩

end
end LevelOneCover
