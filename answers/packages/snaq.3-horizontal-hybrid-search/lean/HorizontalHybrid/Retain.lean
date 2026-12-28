module

public import HorizontalHybrid.Graph

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {G : Network} {a b x y z u v w h : Vertex G} {e f k r : Edge G}
  {c d : List (Vertex G)} {P Q : Edge G → Prop} {U : Vertex G → Prop}

def kept (e : Edge G) :=
  ∀ (_ : e ∈ G.hybrid) f, f ∈ G.hybrid → (G.endpoint f).2 = (G.endpoint e).2 → e ≤ f

lemma keep_unmarked (a : e ∉ G.hybrid) : kept e := fun b => (a b).elim

lemma keep_only (p : kept e) (q : kept f) (a : e ∈ G.hybrid) (b : f ∈ G.hybrid)
    (c : (G.endpoint e).2 = (G.endpoint f).2) : e = f :=
  le_antisymm (p a f b c.symm) (q b e a c)

lemma IsSimpleBinaryCactus.one_missing (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) : ∃ e, OnCycle e c ∧ ¬kept e ∧
      ∀ f, OnCycle f c → f ≠ e → kept f := by
  obtain ⟨h,u,v,t⟩ := n.events i
  obtain ⟨f,b,p,l⟩ := t.2.1
  obtain ⟨e,a,q,r⟩ := t.2.2.1
  have distinct : f ≠ e := by
    intro s
    subst f
    exact t.1 (Prod.mk.inj (l.symm.trans r)).1
  have both (k) (d : k ∈ G.hybrid) (s : (G.endpoint k).2 = h) : k = f ∨ k = e := by
    rcases t.2.2.2 k d (n.include_marked i t.head d (Or.inr s)) with z|z
    · exact Or.inl (n.eq (Or.inl z) (Or.inl l))
    exact Or.inr (n.eq (Or.inl z) (Or.inl r))
  have keep (k) (o : OnCycle k c) (m : k ≤ f) (j : k ≤ e) : kept k := by
    intro g w b s
    rcases both _ b (s.trans (t.child g o)) with rfl|rfl <;> assumption
  rcases lt_or_gt_of_ne distinct with d|d
  · refine ⟨e,q,fun z => d.not_ge (z a f b (by simp [l,r])),?_⟩
    intro k o g h'
    have u' := (both k h' (t.child h' o)).resolve_right g
    subst k
    exact keep _ p le_rfl d.le h'
  refine ⟨f,p,fun z => d.not_ge (z b e a (by simp [l,r])),?_⟩
  intro k o g h'
  have u' := (both k h' (t.child h' o)).resolve_left g
  subst k
  exact keep _ q d.le le_rfl h'

lemma IsSimpleBinaryCactus.separate (n : IsSimpleBinaryCactus G)
    (p : joins e x y) (a : kept e) :
    ¬reach G (fun k => kept k ∧ k ≠ e) x y := by
  intro h
  obtain ⟨c,i,_,f⟩ := n.close p (P := fun k => kept k ∧ k ≠ e) (fun b => b.2 rfl) h.rev
  obtain ⟨e',m,b,_⟩ := n.one_missing i
  exact b ((f _ m).elim (fun e => e.symm ▸ a) And.left)

lemma IsCycle.unbroken (i : IsCycle G c) (m : x ∈ c) (k : y ∈ c)
    (miss : OnCycle e c) (part : ∀ f, OnCycle f c → f ≠ e → P f) :
    reach G P x y := by
  obtain ⟨⟨a,b⟩,o,j⟩ := miss
  let U := reach G P x
  have either (z w) (r : (z,w) ∈ cyclePairs c) : (z = a ∧ w = b) ∨ (U z ↔ U w) := by
    obtain ⟨f,p,q⟩ := i.use r
    by_cases v : f = e
    · subst f
      rcases p.either j with d|⟨d,l⟩
      · exact Or.inl d
      exact (pair_asymm i.1 i.2.1 o (by simpa [d,l] using r)).elim
    have s := p.step (part _ q v)
    exact Or.inr ⟨fun h => h.comp s,fun h => h.comp s.rev⟩
  by_cases d : U b
  · exact around (U := U) m k (fun u v p h => (either u v p).elim
      (fun z => z.2.symm ▸ d) (fun z => z.mp h)) (.refl _ _ _)
  by_contra w
  have g := around (U := fun t => ¬U t) k m (fun u v p h => (either u v p).elim
    (fun z => z.2.symm ▸ d) (fun z => mt z.mpr h)) w
  exact g (.refl _ _ _)

lemma IsSimpleBinaryCactus.within (n : IsSimpleBinaryCactus G)
    (i : IsCycle G c) (m : x ∈ c) (k : y ∈ c) :
    reach G (fun f => kept f ∧ OnCycle f c) x y := by
  obtain ⟨e,p,_,q⟩ := n.one_missing i
  exact i.unbroken m k p (fun f v d => ⟨q f v d,v⟩)

lemma IsSimpleBinaryCactus.spanning (n : IsSimpleBinaryCactus G)
    (x y : Vertex G) : reach G kept x y := by
  induction n.connected x y with
  | refl => exact .refl _ _ _
  | tail _ s ih =>
    obtain ⟨f,p⟩ := s
    by_cases w : f ∈ G.hybrid
    · obtain ⟨c,i,m⟩ := n.marked w
      exact ih.comp ((n.within i (m.mem p.left) (m.mem p.right)).mono (fun _ g => g.1))
    exact ih.comp (p.step (keep_unmarked w))

end
end HorizontalHybrid
