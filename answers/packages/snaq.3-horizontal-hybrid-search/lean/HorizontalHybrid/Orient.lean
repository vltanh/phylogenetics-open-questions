module

public import HorizontalHybrid.Retain

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {G : Network} {a b x y z u v w h : Vertex G} {e f k r : Edge G}
  {c d : List (Vertex G)} {P Q : Edge G → Prop} {U : Vertex G → Prop}

def side (r e : Edge G) := reach G (fun k => kept k ∧ k ≠ e) (G.endpoint r).1

def entersTree (r : Edge G) (x : Vertex G) (e : Edge G) :=
  kept e ∧ touches e x ∧ (e = r ∨ ¬side r e x)

lemma side.root (r e : Edge G) : side r e (G.endpoint r).1 := .refl _ _ _

lemma side.spread (a : side r e x) (b : joins f x y) (m : kept f) (p : f ≠ e) :
    side r e y := reach.comp a (b.step ⟨m,p⟩)

lemma side.other (a : side r e x) (b : joins e x y)
    (n : IsSimpleBinaryCactus G) (m : kept e) : ¬side r e y :=
  fun g => n.separate b m ((reach.rev a).comp g)

lemma side.root_end (m : kept r) (w : touches r x) (p : r ≠ e) : side r e x := by
  rcases w with h|h
  · exact h ▸ side.root _ _
  exact h ▸ (side.root r e).spread (atEnds r) m p

lemma IsSimpleBinaryCactus.source (n : IsSimpleBinaryCactus G)
    (r : Edge G) (m : kept r) (x : Vertex G) :
    ∃! e, entersTree r x e := by
  let good := fun z => ∀ k, touches k x → side r k z
  by_cases touch : touches r x
  · refine ⟨r,⟨m,touch,Or.inl rfl⟩,?_⟩
    rintro f ⟨_,t,b⟩
    by_contra h
    exact (b.resolve_left h) (side.root_end m touch (Ne.symm h))
  have first (z : Vertex G) : (good z ∧ z ≠ x) ∨
      ∃ f y, kept f ∧ joins f y x ∧ good y := by
    induction n.spanning (G.endpoint r).1 z with
    | refl => exact Or.inl ⟨fun _ _ => side.root _ _,fun t => touch (Or.inl t)⟩
    | @tail y z _ s ih =>
      obtain ⟨f,k,p⟩ := s
      rcases ih with g|g
      · by_cases v : z = x
        · subst z
          exact Or.inr ⟨f,y,k,p,g.1⟩
        exact Or.inl ⟨fun l a => (g.1 _ a).spread p k (by
          intro q
          subst l
          exact (p.ends a).elim (Ne.symm g.2) (Ne.symm v)),v⟩
      exact Or.inr g
  obtain ⟨f,y,k,p,g⟩ := (first x).resolve_left (fun g => g.2 rfl)
  refine ⟨f,⟨k,p.right,Or.inr ((g _ p.right).other p n k)⟩,?_⟩
  rintro l ⟨_,q,b⟩
  by_contra v
  exact (b.resolve_left (fun j => touch (j ▸ q))) ((g _ q).spread p k (Ne.symm v))

lemma IsSimpleBinaryCactus.cover (n : IsSimpleBinaryCactus G) (r : Edge G)
    (p : joins e x y) : side r e x ∨ side r e y := by
  by_contra h
  refine h (Or.inl ((n.spanning (G.endpoint r).1 x).transfer (U := side r e) ?_ (side.root _ _)))
  intro f a b k j u
  exact u.spread j k (by
    intro t
    subst f
    exact h ((p.ends j.left).elim (fun d => Or.inl (d ▸ u)) (fun d => Or.inr (d ▸ u))))

lemma IsSimpleBinaryCactus.attachment (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (m : x ∈ c) (s : entersTree r x e) (p : ¬OnCycle e c) :
    ExcludedAt c x r := by
  obtain ⟨y,j⟩ := s.2.1.join
  rcases s.2.2 with eq|gap
  · subst r
    refine ⟨p,?_⟩
    rcases s.2.1 with w|w
    · exact Or.inl (w.symm ▸ Relation.ReflTransGen.refl)
    exact Or.inr (w.symm ▸ Relation.ReflTransGen.refl)
  have away (z : Vertex G) (t : side r e z) : z ∉ c := fun a => gap
    (reach.comp t ((n.within i a m).mono (fun _ l => ⟨l.1,fun v => p (v ▸ l.2)⟩)))
  have span := (n.cover r j).resolve_left gap
  refine ⟨fun v => away _ (side.root r e) (v.mem (atEnds r).left),Or.inl ?_⟩
  let W (z : Vertex G) :=
    side r e z ∧ Relation.ReflTransGen (OutsideStep c x) x z
  have wy : W y := ⟨span,.single ⟨Or.inl rfl,Or.inr (away y span),e,j⟩⟩
  have h := (reach.rev span).transfer (U := W) (fun f a b k q w => by
    have t := w.1.spread q k.1 k.2
    exact ⟨t,w.2.tail ⟨Or.inr (away a w.1),Or.inr (away b t),f,q⟩⟩) wy
  exact h.2

lemma Screen.avoid (s : Screen G r) (i : IsCycle G c) (t : HybridTriple c h u v) :
    ¬ExcludedAt c h r ∧ ¬ExcludedAt c u r ∧ ¬ExcludedAt c v r := s.2 _ _ _ _ i t

lemma entersTree.hit (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (m : x ∈ c) (a : ¬ExcludedAt c x r) (d : entersTree r x e) :
    OnCycle e c := by
  by_contra b
  exact a (n.attachment i m d b)

lemma Screen.hybrid (s : Screen G r) (n : IsSimpleBinaryCactus G)
    (a : e ∈ G.hybrid) (b : kept e) : entersTree r (G.endpoint e).2 e := by
  obtain ⟨c,i,p⟩ := n.marked a
  obtain ⟨h,u,v,t⟩ := n.events i
  have l := t.child a p
  rw [l]
  obtain ⟨f,d,_⟩ := n.source r (keep_unmarked s.1) h
  have k := d.hit n i t.head (s.avoid i t).1
  have q := n.at_hybrid i t k d.2.1
  have j := keep_only b d.1 a q (l.trans (t.child q k).symm)
  exact j.symm ▸ d

end
end HorizontalHybrid
