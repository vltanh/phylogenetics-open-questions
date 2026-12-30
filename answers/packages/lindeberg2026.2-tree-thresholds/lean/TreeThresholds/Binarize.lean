module

public import TreeThresholds.Parents

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X V : Type*} {G : Diagram X V} [DecidableEq X]

omit [DecidableEq X] in
lemma binary_bound (h : G.Binary) : G.DegreeBound 2 := by
  classical
  intro v
  rcases h.2 v with ⟨_,t⟩|⟨_,w,ew,only⟩
  · rcases t with h0|⟨u,w,_,eu,ew,cover⟩
    · exact ⟨∅,by simp,fun x => by simp [show ¬ G.edge v x from fun e => h0 ⟨x,e⟩]⟩
    refine ⟨{u,w},card_le_two,?_⟩
    intro x
    simp only [mem_insert,mem_singleton]
    exact ⟨cover _,by rintro (rfl|rfl) <;> assumption⟩
  exact ⟨{w},by simp,fun x => by
    rw [mem_singleton];exact ⟨only _,by rintro rfl; exact ew⟩⟩

omit [DecidableEq X] in
lemma branching (hu : G.NoUnary) (hd : G.DegreeBound 2) : G.Branches := by
  classical
  intro u
  by_cases h : ∃ v, G.edge u v
  · right
    obtain ⟨v,ev⟩ := h
    obtain ⟨w,ew,ne⟩ := hu _ _ ev
    obtain ⟨B,cap,hs⟩ := hd u
    have sub : ({v,w} : Finset V) ⊆ B := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      exact (hs _).mp (by rcases hx with rfl|rfl <;> assumption)
    have he := eq_of_subset_of_card_le sub (cap.trans (card_pair ne.symm).ge)
    refine ⟨v,w,ne.symm,ev,ew,?_⟩
    intro z e
    have hz := (hs z).mp e
    rw [←he,mem_insert,mem_singleton] at hz
    exact hz
  exact .inl ((G.sinks u).mp h)

namespace Merge
open scoped Classical
noncomputable section

variable [Fintype V]

omit [DecidableEq X] in
lemma out_two (hb : G.Branches) (u : V) :
    (¬ ∃ a : Point G, arc (base u) a) ∨ Couple (fun a : Point G => arc (base u) a) := by
  rcases hb u with h|⟨v,w,ne,ev,ew,cover⟩
  · exact .inl ((no_base_iff G u).mpr ((G.sinks _).mpr h))
  right
  refine ⟨endpoint ev,endpoint ew,fun e => ne (congrArg Point.node e),external ev,external ew,?_⟩
  intro a e
  obtain ⟨g,eg⟩ := base_out e
  rcases cover _ g with e|e
  · left
    subst v
    exact eg
  right
  subst w
  exact eg

omit [DecidableEq X] in
lemma binary (root : G.Rooted) (hb : G.Branches) : (graph G).Binary := by
  refine ⟨rooted root,?_⟩
  intro a
  by_cases e : a.slot = 0
  · left
    rw [show a = base a.node from same rfl e]
    exact ⟨base_parents _ _,out_two hb _⟩
  exact .inr ⟨parents a (Nat.pos_of_ne_zero e),one_child a (Nat.pos_of_ne_zero e)⟩

lemma preserve {i : Input X} {μ : Profile X} {C : V → Finset X} {l : Label X → V}
    (k : G.Local i μ C l) :
    (graph G).Local i μ (fun a => C a.node) (fun p => base (l p)) := by
  refine ⟨k.leaf,?_,k.marked,?_⟩
  · intro a b h
    rcases h with ⟨e,_⟩|⟨_,e,_⟩
    · rw [e]
    exact k.shrink _ _ e
  intro a p hp sub hn
  by_cases e : a.slot = 0
  · obtain ⟨v,h,hv⟩ := k.cover _ _ hp sub (fun he => hn (same he e))
    exact ⟨endpoint h,.inr ⟨e,h,rfl⟩,hv⟩
  have := a.cap
  exact ⟨⟨a.node,a.slot-1,by omega⟩,.inl ⟨rfl,by dsimp;omega⟩,sub⟩

end
end Merge

end TreeThresholdsDraft.Proof
