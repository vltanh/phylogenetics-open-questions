module

public import BlockCover.Double

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B T X Y W U V : Network} {x y : ℕ} {s c : Bool} {S I J O : List Pair}
    {m n : ℕ}

namespace Double

variable (d : Double B x X y Y) (p : Couple B x y c)
    (a : Portfolio X m) (b : Portfolio Y n)
include d p a b

lemma schedule {A : Type} (f : A → Fin m) (g : A → Fin n) (l : A → Bool)
    (all : ∀ i j T, B.TreeDisplay T → ∃ u, Fits c s x y T (l u) ∧
      (x ∈ T.leaves → f u = i) ∧ (y ∈ T.leaves → g u = j)) :
    Plan (double B x X y Y) s A := by
  obtain ⟨w,mw,rw⟩ := a.plan
  obtain ⟨h,mh,rh⟩ := b.plan
  choose o mo ro using p.play
  choose k mk rk using fun u => d.build (mo (l u)) (mw (f u)) (mh (g u))
  refine ⟨k,mk,?_⟩
  intro W hw
  obtain ⟨T,U,V,t,e,v,rfl⟩ := d.embed_cases hw
  obtain ⟨i,r⟩ := rw _ e
  obtain ⟨j,q⟩ := rh _ v
  obtain ⟨u,ok,eq,en⟩ := all i j T t
  exact ⟨u,rk u _ _ _ t e v s (ro _ _ t _ ok)
    (fun z => by rwa [eq z]) (fun z => by rwa [en z])⟩

lemma mixed :
    Pack (double B x X y Y) s (Fin m × Fin n) := by
  obtain ⟨w,mw,rw⟩ := a.pack
  obtain ⟨h,mh,rh⟩ := b.pack
  obtain ⟨T,t,e,f,_⟩ := p.test
  have ne : T.arcs ≠ ∅ := by
    intro r
    exact p.ne ((empty_root r e).symm.trans (empty_root r f))
  refine ⟨fun i => embed T x (w i.1) y (h i.2),fun i => d.embed_display t (mw _) (mh _),?_⟩
  intro S m i j ri rj
  obtain ⟨_,_,_,_,u,v,k⟩ := d.decode m
  obtain ⟨_,i₁,i₂⟩ := k _ _ _ t (mw _) (mh _) _ (Or.inr ne) ri
  obtain ⟨_,j₁,j₂⟩ := k _ _ _ t (mw _) (mh _) _ (Or.inr ne) rj
  exact Prod.ext (rw _ u _ _ (i₁ e) (j₁ e)) (rh _ v _ _ (i₂ f) (j₂ f))

lemma ordinary : Optimal (double B x X y Y) false false (m*n) := by
  have u := schedule (s := false) d p a b (A := Fin m × Fin n)
    Prod.fst Prod.snd (fun _ => true)
    (fun i j _ _ => ⟨(i,j),by simp [Fits],fun _ => rfl,fun _ => rfl⟩)
  exact tight d.binary u (d.mixed p a b) (by simp) (by simp)

omit p in
lemma singletons : Pack (double B x X y Y) true (Fin m ⊕ Fin n) := by
  obtain ⟨w,mw,rw⟩ := a.pack
  obtain ⟨h,mh,rh⟩ := b.pack
  have e := d.top.tip_display d.first.hole
  have f := d.top.tip_display d.y_in
  obtain ⟨X₀,u⟩ := exists_display a.binary
  obtain ⟨Y₀,w₀⟩ := exists_display b.binary
  refine ⟨Sum.elim (fun i => embed (tip x) x (w i) y Y₀)
      (fun j => embed (tip y) x X₀ y (h j)),?_,?_⟩
  · rintro (i|j)
    · exact d.embed_display e (mw _) w₀
    exact d.embed_display f u (mh _)
  intro S m i j
  obtain ⟨O,_,_,_,l,r,k⟩ := d.decode m
  have left (i) (z : Reduced (double B x X y Y) (embed (tip x) x (w i) y Y₀) S true) := by
    have q := k _ _ _ e (mw i) w₀ true (Or.inl rfl) z
    exact And.intro ((reduced_tip _).mp q.1 rfl) (q.2.1 (by simp))
  have right (i) (z : Reduced (double B x X y Y) (embed (tip y) x X₀ y (h i)) S true) := by
    have q := k _ _ _ f u (mh i) true (Or.inl rfl) z
    exact And.intro ((reduced_tip _).mp q.1 rfl) (q.2.2 (by simp))
  cases i <;> cases j <;> intro ri rj
  · exact congrArg Sum.inl (rw _ l _ _ (left _ ri).2 (left _ rj).2)
  · exact (d.ne ((left _ ri).1.symm.trans (right _ rj).1)).elim
  · exact (d.ne ((left _ rj).1.symm.trans (right _ ri).1)).elim
  exact congrArg Sum.inr (rh _ r _ _ (right _ ri).2 (right _ rj).2)

lemma plus (ct : c = true) : Pack (double B x X y Y) true ((Fin m × Fin n) ⊕ Fin n) := by
  obtain ⟨w,mw,rw⟩ := a.pack
  obtain ⟨h,mh,rh⟩ := b.pack
  obtain ⟨T,t,e,f,v⟩ := p.test
  have ty := d.top.tip_display d.y_in
  obtain ⟨X₀,u⟩ := exists_display a.binary
  refine ⟨Sum.elim (fun i : Fin m × Fin n => embed T x (w i.1) y (h i.2))
      (fun j => embed (tip y) x X₀ y (h j)),?_,?_⟩
  · rintro (i|j)
    · exact d.embed_display t (mw _) (mh _)
    exact d.embed_display ty u (mh _)
  intro S m i j
  obtain ⟨O,_,_,o,l,r,k⟩ := d.decode m
  have both (i : Fin _ × Fin _) (z : Reduced (double B x X y Y)
      (embed T x (w i.1) y (h i.2)) S true) := by
    have q := k _ _ _ t (mw _) (mh _) true (Or.inl rfl) z
    exact And.intro (v _ o q.1 ct) (And.intro (q.2.1 e) (q.2.2 f))
  have right (i) (z : Reduced (double B x X y Y) (embed (tip y) x X₀ y (h i)) S true) := by
    have q := k _ _ _ ty u (mh i) true (Or.inl rfl) z
    exact And.intro ((reduced_tip _).mp q.1 rfl) (q.2.2 (by simp))
  cases i <;> cases j <;> intro ri rj
  · exact congrArg Sum.inl (Prod.ext (rw _ l _ _ (both _ ri).2.1 (both _ rj).2.1)
      (rh _ r _ _ (both _ ri).2.2 (both _ rj).2.2))
  · exact (d.ne ((both _ ri).1.symm.trans (right _ rj).1)).elim
  · exact (d.ne ((both _ rj).1.symm.trans (right _ ri).1)).elim
  exact congrArg Sum.inr (rh _ r _ _ (right _ ri).2 (right _ rj).2)
end Double

end
end BlockCover
