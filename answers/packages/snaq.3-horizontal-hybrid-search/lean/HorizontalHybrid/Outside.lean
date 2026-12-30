module

public import HorizontalHybrid.Rooted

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

lemma Ages.marked (l : Ages G (orientedArcs G r dir) age) (e : Edge G)
    (m : e ∈ G.hybrid) (d : e ≠ r) :
    age (embed (G.endpoint e).1) = age (embed (G.endpoint e).2) := by
  have p : direct dir e ∈ orientedArcs G r dir :=
    mem_arcs.mpr (Or.inr (Or.inr ⟨e,d,rfl⟩))
  simpa [direct,m,top,bot] using l.2 _ p

lemma Ages.parents (l : Ages G (orientedArcs G r dir) age) (t : HybridTriple c h u v)
    (b : r ∉ G.hybrid) : age (embed u) = age (embed h) := by
  obtain ⟨e,m,_,p⟩ := t.2.1
  simpa [p] using l.marked e m (fun w => b (w ▸ m))

lemma Ages.no_subdivision (l : Ages G (orientedArcs G r dir) age) (n : IsSimpleBinaryCactus G)
    (p : IsRooted G (orientedArcs G r dir)) : r ∉ G.hybrid := by
  intro b
  have z : age (crown G) = age (embed (G.endpoint r).2) := by
    simpa [mate,b] using l.2 (mate r) (mem_arcs.mpr (Or.inr (Or.inl rfl)))
  have w : event G (G.endpoint r).2 := ⟨r,b,rfl⟩
  obtain ⟨c,u,v,i,t⟩ := w.triple n
  obtain ⟨e,f,q,j⟩ := n.two_marks i t
  have g : ∃ k, k ∈ G.hybrid ∧ (G.endpoint k).2 = (G.endpoint r).2 ∧ k ≠ r := by
    by_cases d : e = r
    · exact ⟨f,((j f).mpr (Or.inr rfl)).1,((j f).mpr (Or.inr rfl)).2,d ▸ q.symm⟩
    exact ⟨e,((j e).mpr (Or.inl rfl)).1,((j e).mpr (Or.inl rfl)).2,d⟩
  obtain ⟨k,m,d,o⟩ := g
  have a : age (embed (G.endpoint k).1) = age (crown G) := by
    rw [l.marked _ m o,d,z]
  have no : ¬∃ h, event G h ∧ embed (G.endpoint k).1 = embed h := by
    rintro ⟨h,⟨e,b',p'⟩,q'⟩
    exact n.no_stack b' m (p'.trans (embed_eq.mp q').symm)
  have y : Relation.TransGen (ReachStep (orientedArcs G r dir)) (crown G)
      (embed (G.endpoint k).1) :=
    by
      obtain ⟨_,d',q'⟩ := (p.2.2.1 (embed (G.endpoint k).1)).cases_tail.resolve_left (embed_ne _)
      exact .tail' d' q'
  have lt := l.decline n y
  simp [priority,a] at lt
  exact no ⟨_,lt,rfl⟩

lemma IsSimpleBinaryCactus.bridge (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (m : x ∈ c) (p : joins e x y) (o : ¬OnCycle e c) :
    ¬reach G (fun k => k ≠ e) x y := by
  intro w
  obtain ⟨d,j,k,_⟩ := n.close p (P := fun k => k ≠ e) (fun l => l rfl) w.rev
  exact o ((n.one j i (k.mem p.left) m).mp k)

lemma outside_away (m : x ∈ c) (j : z ≠ x) (k : touches e x)
    (p : Relation.ReflTransGen (OutsideStep c z) z y) :
    reach G (fun f => f ≠ e) z y ∧ y ≠ x := by
  have q (w) (v : w = z ∨ w ∉ c) : w ≠ x := by
    rintro rfl
    exact v.elim (Ne.symm j) (fun g => g m)
  induction p with
  | refl => exact ⟨.refl _ _ _,j⟩
  | @tail a b _ s ih =>
    obtain ⟨_,d,f,u⟩ := s
    have l : f ≠ e := by
      intro g
      subst f
      exact (u.ends k).elim (Ne.symm ih.2) (Ne.symm (q _ d))
    exact ⟨ih.1.comp (u.step l),q _ d⟩

lemma IsSimpleBinaryCactus.excluded_side (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (m : x ∈ c) (j : z ≠ x) (l : z ∈ c)
    (p : joins e x y) (o : ¬OnCycle e c) (a : ExcludedAt c z r) :
    r ≠ e ∧ reach G (fun f => f ≠ e) x (G.endpoint r).1 := by
  have q := (n.within i m l).mono (Q := fun f => f ≠ e)
    (fun _ k d => o (d ▸ k.2))
  have not_r (b : Vertex G) (t : touches r b)
      (u : Relation.ReflTransGen (OutsideStep c z) z b) :
      r ≠ e ∧ reach G (fun f => f ≠ e) x b := by
    obtain ⟨s,d⟩ := outside_away m j p.left u
    refine ⟨fun h => ?_,q.comp s⟩
    subst r
    have w := (p.ends t).resolve_left d
    exact n.bridge i m p o (w ▸ q.comp s)
  rcases a.2 with b|b
  · exact not_r _ (atEnds _).left b
  obtain ⟨d,v⟩ := not_r _ (atEnds _).right b
  exact ⟨d,v.comp ((atEnds _).rev.step d)⟩

lemma IsRooted.no_entry (p : IsRooted G (orientedArcs G r dir)) (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (m : x ∈ c) (j : z ≠ x) (l : z ∈ c)
    (q : incoming r dir x e) (o : ¬OnCycle e c) (a : ExcludedAt c z r) : False := by
  obtain ⟨y,t⟩ := q.touch.join
  obtain ⟨d,k⟩ := n.excluded_side i m j l t o a
  let U (v : RootVertex G) :=
    v = crown G ∨ ∃ w, v = embed w ∧ reach G (fun f => f ≠ e) x w
  have h (v : RootVertex G) : U v := by
    induction p.2.2.1 v with
    | refl => exact Or.inl rfl
    | tail _ s ih =>
      obtain ⟨b,u,rfl,rfl⟩ := s
      rcases mem_arcs.mp u with rfl|rfl|⟨f,b,rfl⟩
      · exact Or.inr ⟨_,rfl,k⟩
      · exact Or.inr ⟨_,rfl,k.comp ((atEnds _).step d)⟩
      right
      refine ⟨_,rfl,?_⟩
      by_cases w : f = e
      · subst f
        rw [q.terminal (Ne.symm d)]
        exact .refl _ _ _
      rcases ih with c|⟨v,g,h⟩
      · exact (embed_ne _ c).elim
      rw [← embed_eq.mp g] at h
      exact h.comp ((way dir f).step w)
  rcases h (embed y) with d|⟨v,g,w⟩
  · exact embed_ne y d
  exact n.bridge i m t o ((embed_eq.mp g).symm ▸ w)

end
end HorizontalHybrid
