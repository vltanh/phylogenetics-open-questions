module

public import RFOrder.Marks

@[expose] public section

namespace RFOrder

open Relation

private lemma maximal_lift {V L : Type} [Fintype V] {G : Net V L} {h : V → Prop}
    (ok : Choice G h (stampFor G h) (maximalArcs G h))
    {p y z : V} (c : cover G p y) (hp : h p) (hy : h y) (a : maximalArcs G h z p) :
    Free G h (stampFor G h) z y := by
  have zp : Strict G z p ∧ stampFor G h z = stampFor G h p := by
    rcases a with d|e
    · exact ⟨⟨d.1,d.2.1⟩,(ok.clocks z p d).1 hp⟩
    · exact ⟨e.1,e.2.2.2⟩
  have ne : z ≠ y := by
    intro e
    exact zp.1.2 (G.anti _ _ zp.1.1 (e.symm ▸ c.1))
  refine ⟨⟨zp.1.1.trans c.1,ne⟩,?_,hy,zp.2.trans ((ok.clocks p y c).1 hy)⟩
  intro d
  exact c.2.1 ((d.2.2 p zp.1.1 c.1).resolve_left zp.1.2)

theorem stack_alternative {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop)
    (ok : Choice G h (stampFor G h) (maximalArcs G h))
    (p y : V) (c : cover G p y) (hp : h p) (hy : h y) :
    ∃ e, Choice G h (stampFor G h) e ∧ e ≠ maximalArcs G h := by
  obtain ⟨a,b,u,v,n⟩ := (ok.count p).mp hp
  have left := maximal_lift ok c hp hy u
  have right := maximal_lift ok c hp hy v
  let e := fun z w => maximalArcs G h z w ∧ ¬ (z = a ∧ w = y)
  have core (z w) (d : cover G z w) : e z w := by
    refine ⟨.inl d,?_⟩
    rintro ⟨rfl,rfl⟩
    exact left.2.1 d
  refine ⟨e,⟨ok.clocks,ok.exits,fun z w => ⟨core z w, fun z => z.1⟩,?_⟩,?_⟩
  · intro w
    rw [ok.count w]
    constructor
    · intro hw
      by_cases eq : w = y
      · subst w
        refine ⟨p,b,core _ _ c,⟨.inr right,fun q => n q.1.symm⟩,?_⟩
        rcases v with d|f
        · exact d.2.1.symm
        · exact f.1.2.symm
      obtain ⟨l,r,q,s,t⟩ := hw
      exact ⟨l,r,⟨q,fun a => eq a.2⟩,⟨s,fun a => eq a.2⟩,t⟩
    · rintro ⟨l,r,q,s,t⟩
      exact ⟨l,r,q.1,s.1,t⟩
  · intro eq
    have ha : e a y := by rw [eq]; exact .inr left
    exact ha.2 ⟨rfl,rfl⟩

private lemma no_extra {V L : Type} [Fintype V] {G : Net V L} {h : V → Prop}
    {t : V → ℕ} {e : V → V → Prop} (ok : Choice G h t e)
    (ns : ∀ p y, cover G p y → h p → h y → False) : e = cover G := by
  funext x y
  apply propext
  refine ⟨fun a => ?_,(ok.inOut _ _).1⟩
  rcases (ok.inOut _ _).2 a with c|f
  · exact c
  obtain ⟨p,d,c⟩ := ((cover_paths G _ _).mpr f.1.1).cases_tail.resolve_left (Ne.symm f.1.2)
  have ne : x ≠ p := by
    intro m;subst p;exact f.2.1 c
  exact (ns p y c ((equal_times G _ _ ok.clocks x y f.1.1).mp f.2.2.2 p
    ⟨(cover_paths G _ _).mp d,ne⟩ c.1) f.2.2.1).elim

theorem unique_completion {V L : Type} [Fintype V] (G : Net V L)
    (valid : Admits G (leastMarks G (fun _ => False))) :
    (∃! e, ∃ h t, Choice G h t e) ↔
      (∀ p y, cover G p y → leastMarks G (fun _ => False) p →
        leastMarks G (fun _ => False) y → False) ∧
      (∀ z, ¬ leastMarks G (fun _ => False) z →
        ¬ Admits G (leastMarks G (fun v => v = z))) := by
  let m := leastMarks G (fun _ => False)
  have base : Choice G m (stampFor G m) (maximalArcs G m) :=
    marks_sufficient G _ m (least_closed _ _) valid
  constructor
  · intro uniq
    constructor
    · intro p y c hp hy
      obtain ⟨e,q,n⟩ := stack_alternative G m base p y c hp hy
      exact n (uniq.unique ⟨_,_,q⟩ ⟨_,_,base⟩)
    · intro z nz a
      obtain ⟨h,t,e,seed,q⟩ := (closure_test G _).mp a
      have eq : e = maximalArcs G m := uniq.unique ⟨_,_,q⟩ ⟨_,_,base⟩
      have two := (q.count z).mp (seed z rfl)
      rw [eq] at two
      exact nz ((base.count z).mpr two)
  rintro ⟨ns,reject⟩
  refine ⟨maximalArcs G m,⟨_,_,base⟩,?_⟩
  rintro e ⟨h,t,q⟩
  have sub (z) (hz : h z) : m z := by
    by_contra no
    exact reject z no ((closure_test G _).mpr ⟨h,t,e,fun v eq => eq.symm ▸ hz,q⟩)
  exact (no_extra q (fun p y c hp hy => ns p y c (sub p hp) (sub y hy))).trans
    (no_extra base ns).symm

end RFOrder
