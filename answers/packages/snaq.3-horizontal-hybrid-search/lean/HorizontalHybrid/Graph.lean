module

public import HorizontalHybrid.Circle

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {G : Network} {a b x y z u v w h : Vertex G} {e f k r : Edge G}
  {c d : List (Vertex G)} {P Q : Edge G → Prop} {U : Vertex G → Prop}

lemma joins.rev (p : joins e x y) : joins e y x := p.symm

lemma joins.left (p : joins e x y) : touches e x := by
  rcases p with b|b <;> simp [touches,b]

lemma joins.right (p : joins e x y) : touches e y := p.rev.left

lemma joins.ends (p : joins e x y) (q : touches e z) : z = x ∨ z = y := by
  rcases p with b|b <;> simp [touches,b] at q <;> tauto

lemma joins.unique (p : joins e x y) (q : joins e x z) : y = z := by
  unfold joins at *
  grind

lemma joins.either (p : joins e x y) (q : joins e u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold joins at *
  grind

lemma touches.join (p : touches e x) : ∃ y, joins e x y := by
  rcases p with p|p
  · exact ⟨(G.endpoint e).2,Or.inl (by rw [← p])⟩
  exact ⟨(G.endpoint e).1,Or.inr (by rw [← p])⟩

lemma atEnds (e : Edge G) : joins e (G.endpoint e).1 (G.endpoint e).2 := Or.inl rfl

lemma IsSimpleBinaryCactus.ne (n : IsSimpleBinaryCactus G) (p : joins e x y) :
    x ≠ y := by
  intro r
  rcases p with p|p <;> exact n.2.1 e (by simp [p,r])

lemma IsSimpleBinaryCactus.eq (n : IsSimpleBinaryCactus G)
    (p : joins e x y) (q : joins f x y) : e = f := by
  apply n.2.2.1
  rcases q with q|q
  · simpa only [q] using p
  simpa only [q] using p.rev

lemma IsSimpleBinaryCactus.connected (n : IsSimpleBinaryCactus G) (x y : Vertex G) :
    Relation.ReflTransGen (Adj G) x y := n.2.2.2.1 _ _

lemma IsSimpleBinaryCactus.binary (n : IsSimpleBinaryCactus G) (x : Vertex G) :
    degree G x = 1 ∨ degree G x = 3 := n.2.2.2.2.1 _

lemma IsSimpleBinaryCactus.one (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (j : IsCycle G d) (m : x ∈ c) (k : x ∈ d) :
    OnCycle e c ↔ OnCycle e d := n.2.2.2.2.2.1 _ _ i j ⟨x,m,k⟩ e

lemma IsSimpleBinaryCactus.events (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) : ∃ h u v, HybridTriple c h u v := n.2.2.2.2.2.2.1 _ i

lemma IsSimpleBinaryCactus.marked (n : IsSimpleBinaryCactus G)
    (m : e ∈ G.hybrid) : ∃ c, IsCycle G c ∧ OnCycle e c := n.2.2.2.2.2.2.2 e m

lemma OnCycle.mem (p : OnCycle e c) (t : touches e x) : x ∈ c := by
  obtain ⟨⟨a,b⟩,m,k⟩ := p
  rcases k.ends t with r|r
  · exact r.symm ▸ pair_left m
  exact r.symm ▸ pair_right m

lemma OnCycle.pair (p : OnCycle e c) (j : joins e x y) :
    (x,y) ∈ cyclePairs c ∨ (y,x) ∈ cyclePairs c := by
  obtain ⟨⟨a,b⟩,m,k⟩ := p
  rcases j.either k with ⟨r,s⟩|⟨r,s⟩
  · exact Or.inl (by simpa [r,s] using m)
  exact Or.inr (by simpa [r,s] using m)

lemma IsCycle.use (i : IsCycle G c) (m : (x,y) ∈ cyclePairs c) :
    ∃ f, joins f x y ∧ OnCycle f c := by
  obtain ⟨f,b⟩ := i.2.2 _ m
  exact ⟨f,b,_,m,b⟩

lemma IsCycle.on (i : IsCycle G c) (x : Vertex G) (m : x ∈ c) :
    ∃ f, OnCycle f c ∧ touches f x := by
  obtain ⟨_,q⟩ := pair_next m
  obtain ⟨f,j,k⟩ := i.use q
  exact ⟨f,k,j.left⟩

lemma HybridTriple.head (t : HybridTriple c h u v) : h ∈ c := by
  obtain ⟨e,_,p,r⟩ := t.2.1
  exact p.mem (Or.inr (by simp [r]))

lemma HybridTriple.left (t : HybridTriple c h u v) : u ∈ c := by
  obtain ⟨e,_,p,r⟩ := t.2.1
  exact p.mem (Or.inl (by simp [r]))

lemma HybridTriple.flip (t : HybridTriple c h u v) : HybridTriple c h v u :=
  ⟨t.1.symm,t.2.2.1,t.2.1,fun _ m p => (t.2.2.2 _ m p).symm⟩

lemma HybridTriple.child (t : HybridTriple c h u v)
    (m : e ∈ G.hybrid) (p : OnCycle e c) : (G.endpoint e).2 = h := by
  rcases t.2.2.2 _ m p with q|q <;> simp [q]

lemma IsSimpleBinaryCactus.include_marked (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (s : x ∈ c) (m : e ∈ G.hybrid) (q : touches e x) :
    OnCycle e c := by
  obtain ⟨d,j,p⟩ := n.marked m
  exact (n.one j i (p.mem q) s).mp p

lemma IsSimpleBinaryCactus.child (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (t : HybridTriple c h u v) (s : x ∈ c)
    (m : e ∈ G.hybrid) (q : touches e x) : (G.endpoint e).2 = h :=
  t.child m (n.include_marked i s m q)

lemma IsSimpleBinaryCactus.parents (n : IsSimpleBinaryCactus G)
    (t : HybridTriple c h u v) : u ≠ h := by
  obtain ⟨e,_,_,p⟩ := t.2.1
  exact n.ne (e := e) (Or.inl p)

lemma IsSimpleBinaryCactus.triple_edges (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (p : OnCycle e c) (q : OnCycle f c) (s : OnCycle k c)
    (a : touches e x) (b : touches f x) (d : touches k x) :
    e = f ∨ f = k ∨ e = k := by
  obtain ⟨y,ey⟩ := a.join
  obtain ⟨z,fz⟩ := b.join
  obtain ⟨w,kw⟩ := d.join
  have left (u : (x,y) ∈ cyclePairs c) (v : (x,z) ∈ cyclePairs c) : e = f :=
    n.eq ey (by rw [pair_unique i.1 u v];exact fz)
  have right (u : (y,x) ∈ cyclePairs c) (v : (z,x) ∈ cyclePairs c) : e = f :=
    n.eq ey (by rw [pair_before i.1 u v];exact fz)
  rcases p.pair ey with a|a <;> rcases q.pair fz with b|b
  · exact Or.inl (left a b)
  · rcases s.pair kw with j|j
    · exact Or.inr (Or.inr (n.eq ey (by rw [pair_unique i.1 a j];exact kw)))
    exact Or.inr (Or.inl (n.eq fz (by rw [pair_before i.1 b j];exact kw)))
  · rcases s.pair kw with j|j
    · exact Or.inr (Or.inl (n.eq fz (by rw [pair_unique i.1 b j];exact kw)))
    exact Or.inr (Or.inr (n.eq ey (by rw [pair_before i.1 a j];exact kw)))
  exact Or.inl (right a b)

lemma IsSimpleBinaryCactus.at_hybrid (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (t : HybridTriple c h u v)
    (p : OnCycle e c) (a : touches e h) : e ∈ G.hybrid := by
  obtain ⟨f,m,q,b⟩ := t.2.1
  obtain ⟨k,s,r,d⟩ := t.2.2.1
  rcases n.triple_edges i p q r a (Or.inr (by simp [b])) (Or.inr (by simp [d])) with g|g|g
  · exact g.symm ▸ m
  · exact (t.1 (Prod.mk.inj (b.symm.trans (g ▸ d : G.endpoint f = (v,h)))).1).elim
  exact g.symm ▸ s

lemma IsSimpleBinaryCactus.no_stack (n : IsSimpleBinaryCactus G)
    (a : e ∈ G.hybrid) (b : f ∈ G.hybrid) :
    (G.endpoint e).2 ≠ (G.endpoint f).1 := by
  intro s
  obtain ⟨c,i,p⟩ := n.marked a
  obtain ⟨h,u,v,t⟩ := n.events i
  have z := n.child i t (p.mem (atEnds e).right) b (Or.inl s.symm)
  exact n.2.1 f (s.symm.trans ((t.child a p).trans z.symm))

def reach (G : Network) (P : Edge G → Prop) :=
  Relation.ReflTransGen (fun x y => ∃ e, P e ∧ joins e x y)

lemma reach.refl (G : Network) (P : Edge G → Prop) (x : Vertex G) : reach G P x x :=
  Relation.ReflTransGen.refl

lemma joins.step (p : joins e x y) (m : P e) : reach G P x y :=
  Relation.ReflTransGen.single ⟨e,m,p⟩

lemma reach.comp (p : reach G P x y) (q : reach G P y z) : reach G P x z :=
  Relation.ReflTransGen.trans p q

lemma reach.rev (p : reach G P x y) : reach G P y x := by
  induction p with
  | refl => exact .refl _ _ _
  | tail _ r ih =>
    obtain ⟨e,m,k⟩ := r
    exact (k.rev.step m).comp ih

lemma reach.transfer (p : reach G P x y)
    (g : ∀ e a b, P e → joins e a b → U a → U b) (hx : U x) : U y := by
  induction p with
  | refl => exact hx
  | tail _ r ih =>
    obtain ⟨e,m,k⟩ := r
    exact g _ _ _ m k ih

lemma reach.mono (p : reach G P x y) (g : ∀ e, P e → Q e) : reach G Q x y :=
  p.transfer (U := reach G Q x) (fun e _ _ m k h => h.comp (k.step (g e m))) (.refl _ _ _)

lemma IsSimpleBinaryCactus.close (n : IsSimpleBinaryCactus G)
    (p : joins e x y) (a : ¬P e) (b : reach G P y x) :
    ∃ c, IsCycle G c ∧ OnCycle e c ∧ ∀ f, OnCycle f c → f = e ∨ P f := by
  obtain ⟨c,d,l,m,t⟩ := close_chain b (n.ne p) (by
    rintro ⟨f,k,u⟩
    exact a (n.eq u p.rev ▸ k))
  refine ⟨c,⟨d,l,?_⟩,?_,?_⟩
  · rintro ⟨u,v⟩ w
    rcases t u v w with ⟨rfl,rfl⟩|⟨f,_,j⟩
    · exact ⟨e,p⟩
    exact ⟨f,j⟩
  · exact ⟨_,m,p⟩
  rintro f ⟨⟨u,v⟩,w,j⟩
  rcases t u v w with ⟨rfl,rfl⟩|⟨k,r,s⟩
  · exact Or.inl (n.eq j p)
  exact Or.inr (n.eq s j ▸ r)

end
end HorizontalHybrid
