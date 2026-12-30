module

public import RFOrder.MarkDefs
public import RFOrder.Complete

@[expose] public section

namespace RFOrder

open Finset Relation
open scoped Classical

theorem least_closed {V L : Type} (G : Net V L) (s : V → Prop) :
    ClosedMarks G s (leastMarks G s) := by
  refine ⟨fun x hx _ h => h.init x hx,fun x hx _ h => h.multi x hx,
    fun x hx _ h => h.unary x hx,fun x y c u hy r h => h.parent x y c u (hy r h),?_⟩
  intro x y c p r h
  apply h.back x y c
  clear c
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    exact ih.tail (e.imp_right fun ⟨a,b⟩ => ⟨a,b r h⟩)

private lemma growing {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop) (x y : V)
    (c : Join G h x y) : beforeSet G h x ⊆ beforeSet G h y := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.tail c⟩

theorem stamp_clock {V L : Type} [Fintype V] (G : Net V L) (s h : V → Prop)
    (law : ClosedMarks G s h) : ClockCover G h (stampFor G h) := by
  intro x y c
  have sub := growing G h x y (.inl c)
  constructor
  · intro mark
    exact congrArg Finset.card (Subset.antisymm sub (growing G h y x (.inr ⟨c,mark⟩)))
  · intro tree
    apply card_lt_card
    refine ⟨sub,?_⟩
    intro rev
    have m : y ∈ beforeSet G h y := mem_filter.mpr ⟨mem_univ _,.refl⟩
    exact tree (law.back x y c (mem_filter.mp (rev m)).2)

private lemma lower_mark {V L : Type} [Fintype V] {G : Net V L} {h : V → Prop}
    {t : V → ℕ} {e : V → V → Prop} (ok : Choice G h t e) {x y : V} (a : e x y) :
    ∃ z, cover G z y ∧ reach G x z ∧ (x ≠ z → h z) := by
  rcases (ok.inOut _ _).2 a with c|f
  · exact ⟨x,c,.refl,fun ne => (ne rfl).elim⟩
  obtain ⟨z,p,c⟩ := ((cover_paths G _ _).mpr f.1.1).cases_tail.resolve_left (Ne.symm f.1.2)
  have xz := (cover_paths G _ _).mp p
  exact ⟨z,c,xz,fun ne =>
    (equal_times G h t ok.clocks x y f.1.1).mp f.2.2.2 z ⟨xz,ne⟩ c.1⟩

theorem marks_necessary {V L : Type} [Fintype V] (G : Net V L) (s h : V → Prop)
    (t : V → ℕ) (e : V → V → Prop) (seed : ∀ v, s v → h v) (ok : Choice G h t e) :
    ClosedMarks G s h ∧ Admits G h := by
  refine ⟨⟨seed,?_,ok.exits.2,?_,?_⟩,?_,ok.exits.1⟩
  · rintro y ⟨a,b,u,v,n⟩
    exact (ok.count y).mpr ⟨a,b,(ok.inOut _ _).1 u,(ok.inOut _ _).1 v,n⟩
  · intro x y _ unique hy
    obtain ⟨a,b,u,v,n⟩ := (ok.count y).mp hy
    obtain ⟨p,cp,_,ma⟩ := lower_mark ok u
    obtain ⟨q,cq,_,mb⟩ := lower_mark ok v
    rw [unique _ cp] at ma
    rw [unique _ cq] at mb
    by_cases ax : a = x
    · exact mb (fun bx => n (ax.trans bx.symm))
    · exact ma ax
  · intro x y c back
    have weak (u v) (p : ReflTransGen (Join G h) u v) : t u ≤ t v := by
      induction p with
      | refl => exact le_rfl
      | @tail a b _ z ih =>
        rcases z with z|⟨z,hb⟩
        · by_cases hb : h b
          · exact ih.trans ((ok.clocks _ _ z).1 hb).le
          · exact ih.trans ((ok.clocks _ _ z).2 hb).le
        · exact ih.trans ((ok.clocks _ _ z).1 hb).ge
    by_contra n
    exact (weak _ _ back).not_gt ((ok.clocks x y c).2 n)
  · intro y hy
    obtain ⟨_,_,a,_,_⟩ := (ok.count y).mp hy
    obtain ⟨z,c,_⟩ := lower_mark ok a
    exact ⟨z,c⟩

theorem marks_sufficient {V L : Type} [Fintype V] (G : Net V L) (s h : V → Prop)
    (law : ClosedMarks G s h) (valid : Admits G h) :
    Choice G h (stampFor G h) (maximalArcs G h) := by
  have time := stamp_clock G s h law
  refine ⟨time,⟨valid.2,law.unary⟩,fun _ _ => ⟨Or.inl,id⟩,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x,c⟩ := valid.1 y hy
    by_cases u : ∀ z, cover G z y → z = x
    · have hx := law.parent x y c u hy
      obtain ⟨z,d⟩ := valid.1 x hx
      have ne : z ≠ y := by
        intro eq
        exact d.2.1 (G.anti z x d.1 (eq.symm ▸ c.1))
      have no : ¬cover G z y := fun e => d.2.1 (u z e)
      exact ⟨z,x,.inr ⟨⟨d.1.trans c.1,ne⟩,no,hy,
        ((time z x d).1 hx).trans ((time x y c).1 hy)⟩,.inl c,d.2.1⟩
    · push Not at u
      obtain ⟨z,d,n⟩ := u
      exact ⟨z,x,.inl d,.inl c,n⟩
  · rintro ⟨x,z,a,b,n⟩
    rcases a with a|a
    · rcases b with b|b
      · exact law.multi y ⟨x,z,a,b,n⟩
      · exact b.2.2.1
    · exact a.2.2.1

theorem closure_test {V L : Type} [Fintype V] (G : Net V L) (s : V → Prop) :
    Admits G (leastMarks G s) ↔
      ∃ h t e, (∀ v, s v → h v) ∧ Choice G h t e := by
  have k := least_closed G s
  constructor
  · intro a
    exact ⟨_,_,_,k.init,marks_sufficient G s _ k a⟩
  · rintro ⟨h,t,e,seed,ok⟩
    obtain ⟨l,v⟩ := marks_necessary G s h t e seed ok
    refine ⟨fun x hx => v.1 x (hx h l),?_⟩
    intro x
    rcases v.2 x with tip|⟨y,c,tree⟩
    · exact .inl tip
    · exact .inr ⟨y,c,fun hy => tree (hy h l)⟩

end RFOrder
