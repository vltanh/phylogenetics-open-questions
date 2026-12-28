module

public import HorizontalHybrid.Arcs

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {G : Network} {a b x y z u v w h : Vertex G} {e f k r : Edge G}
  {c d : List (Vertex G)} {P Q : Edge G → Prop} {U : Vertex G → Prop}
variable {dir : Edge G → Bool} {A : List (Arc G)} {age : RootVertex G → ℕ}
    {a₀ : Arc G} {u₀ v₀ : RootVertex G}

open scoped Classical

def event (G : Network) (x : Vertex G) := ∃ f ∈ G.hybrid, (G.endpoint f).2 = x

lemma HybridTriple.event (t : HybridTriple c h u v) : event G h := by
  obtain ⟨f,b,_,r⟩ := t.2.1
  exact ⟨f,b,by simp [r]⟩

lemma event.triple (a : event G x) (n : IsSimpleBinaryCactus G) :
    ∃ c u v, IsCycle G c ∧ HybridTriple c x u v := by
  obtain ⟨f,b,rfl⟩ := a
  obtain ⟨c,i,m⟩ := n.marked b
  obtain ⟨h,u,v,t⟩ := n.events i
  exact ⟨c,u,v,i,(t.child b m).symm ▸ t⟩

lemma IsSimpleBinaryCactus.parent_ordinary (n : IsSimpleBinaryCactus G)
    (t : HybridTriple c h u v) : ¬event G u := by
  obtain ⟨e,b,_,q⟩ := t.2.1
  rintro ⟨f,m,p⟩
  exact n.no_stack m b (by simp [q,p])

lemma IsSimpleBinaryCactus.two_marks (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (t : HybridTriple c h u v) :
    ∃ f k, f ≠ k ∧ ∀ e, (e ∈ G.hybrid ∧ (G.endpoint e).2 = h) ↔ e = f ∨ e = k := by
  obtain ⟨f,m,_,p⟩ := t.2.1
  obtain ⟨k,b,_,q⟩ := t.2.2.1
  refine ⟨f,k,?_,fun e => ⟨?_,?_⟩⟩
  · intro z
    subst k
    exact t.1 (Prod.mk.inj (p.symm.trans q)).1
  · rintro ⟨d,j⟩
    rcases t.2.2.2 e d (n.include_marked i t.head d (Or.inr j)) with w|w
    · exact Or.inl (n.eq (Or.inl w) (Or.inl p))
    exact Or.inr (n.eq (Or.inl w) (Or.inl q))
  rintro (rfl|rfl)
  · exact ⟨m,by simp [p]⟩
  exact ⟨b,by simp [q]⟩

lemma IsSimpleBinaryCactus.mark_count (n : IsSimpleBinaryCactus G) (a : event G x) :
    (univ.filter (fun e => e ∈ G.hybrid ∧ (G.endpoint e).2 = x)).card = 2 := by
  obtain ⟨c,u,v,i,t⟩ := a.triple n
  obtain ⟨f,k,d,w⟩ := n.two_marks i t
  rw [show univ.filter (fun e => e ∈ G.hybrid ∧ (G.endpoint e).2 = x) = {f,k} from by
    ext e
    simp [w],card_pair d]

lemma IsSimpleBinaryCactus.hybrid_degree (n : IsSimpleBinaryCactus G)
    (a : event G x) : degree G x = 3 := by
  have b : 2 ≤ degree G x := by
    rw [← n.mark_count a]
    apply card_le_card
    intro f p
    exact mem_filter.mpr ⟨mem_univ _,Or.inr (mem_filter.mp p).2.2⟩
  rcases n.binary x with h|h
  · omega
  exact h

lemma Screen.one (s : Screen G r) (n : IsSimpleBinaryCactus G) (p : ¬event G x) :
    indegree (orientedArcs G r (orient r)) (embed x) = 1 := by
  obtain ⟨f,a,uniq⟩ := n.source r (keep_unmarked s.1) x
  rw [n.input,card_eq_one]
  refine ⟨f,?_⟩
  ext y
  rw [inSet_mem,mem_singleton]
  refine ⟨fun q => ?_,fun t => t.symm ▸ (s.direction n a.1).mpr a⟩
  have u : y ∉ G.hybrid := fun m => p ⟨y,m,q.mark m s.1⟩
  exact uniq y ((s.direction n (keep_unmarked u)).mp q)

lemma Screen.two (s : Screen G r) (n : IsSimpleBinaryCactus G) (p : event G x) :
    indegree (orientedArcs G r (orient r)) (embed x) = 2 := by
  obtain ⟨c,u,v,i,t⟩ := p.triple n
  rw [n.input,← n.mark_count p]
  congr 1
  ext e
  simp only [inSet_mem,mem_filter,mem_univ,true_and]
  refine ⟨fun q => ?_,fun g => incoming.of_mark g.1 g.2⟩
  have m : e ∈ G.hybrid := by
    by_contra b
    have d := (s.direction n (keep_unmarked b)).mp q
    exact b (n.at_hybrid i t (d.hit n i t.head (s.avoid i t).1) q.touch)
  exact ⟨m,q.mark m s.1⟩

lemma Screen.ordinary_entry (s : Screen G r) (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (t : HybridTriple c h u v) :
    ∃ e, OnCycle e c ∧ e ∉ G.hybrid ∧ incoming r (orient r) u e := by
  obtain ⟨f,a,_⟩ := n.source r (keep_unmarked s.1) u
  have z := (s.direction n a.1).mpr a
  exact ⟨f,a.hit n i t.left (s.avoid i t).2.1,
    fun m => n.parent_ordinary t ⟨f,m,z.mark m s.1⟩,z⟩

lemma IsRooted.local_input (p : IsRooted G A) (n : IsSimpleBinaryCactus G) (x : Vertex G) :
    indegree A (embed x) = if event G x then 2 else 1 := by
  by_cases j : event G x
  · rw [ite_eq_left j]
    have q := p.2.2.2.2.2 _ (n.hybrid_degree j)
    unfold event at j
    rw [ite_eq_left j] at q
    exact q.1
  rw [ite_eq_right j]
  rcases n.binary x with m|m
  · exact (p.2.2.2.2.1 _ m).1
  have q := p.2.2.2.2.2 _ m
  unfold event at j
  rw [ite_eq_right j] at q
  exact q.1

lemma IsRooted.only_marked (p : IsRooted G (orientedArcs G r dir))
    (n : IsSimpleBinaryCactus G) (a : event G x) (d : incoming r dir x e) :
    e ∈ G.hybrid := by
  have eq : univ.filter (fun k => k ∈ G.hybrid ∧ (G.endpoint k).2 = x) = inSet r dir x := by
    apply eq_of_subset_of_card_le
    · intro f b
      obtain ⟨m,j⟩ := (mem_filter.mp b).2
      exact inSet_mem.mpr (incoming.of_mark m j)
    rw [← n.input,n.mark_count a,p.local_input n,ite_eq_left a]
  exact (mem_filter.mp (eq.symm ▸ inSet_mem.mpr d :
    e ∈ univ.filter (fun k => k ∈ G.hybrid ∧ (G.endpoint k).2 = x))).2.1

end
end HorizontalHybrid
