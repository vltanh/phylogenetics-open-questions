module

public import RFOrder.Covers

@[expose] public section

namespace RFOrder

open Finset Relation

private lemma path_iff {V L : Type} [Fintype V] {G : Net V L} {h : V → Prop}
    {t : V → ℕ} {e : V → V → Prop} (ok : Choice G h t e) (x y : V) :
    ReflTransGen e x y ↔ reach G x y := by
  constructor
  · intro p
    induction p with
    | refl => exact .refl
    | tail _ edge ih =>
      rcases (ok.inOut _ _).2 edge with a|b
      · exact ih.trans a.1
      · exact ih.trans b.1.1
  · intro p
    have a := (cover_paths G x y).mpr p
    clear p
    induction a with
    | refl => exact .refl
    | tail _ c ih => exact ih.tail ((ok.inOut _ _).1 c)

theorem make_choice {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop)
    (t : V → ℕ) (e : V → V → Prop) (ok : Choice G h t e) :
    ∃ H : Net V L, H.arc = e ∧ H.tip = G.tip ∧ (∀ x y, reach H x y ↔ reach G x y) ∧
    hybrid H = h ∧ treeChild H ∧ reduced H ∧ timeLaw H t := by
  have strict (x y) (a : e x y) : x ≠ y := by
    rcases (ok.inOut _ _).2 a with c|d
    · exact c.2.1
    · exact d.1.2
  let H : Net V L := {
    arc := e
    tip := G.tip
    proper := strict
    anti := fun x y a b => G.anti x y ((path_iff ok _ _).mp a) ((path_iff ok _ _).mp b)
    terminal := fun i z p => G.terminal i z ((path_iff ok _ _).mp p)
  }
  have mark : hybrid H = h := funext fun x => propext (ok.count x).symm
  refine ⟨H,rfl,rfl,path_iff ok,mark,?_,?_,?_⟩
  · intro x
    rcases ok.exits.1 x with tip|⟨y,xy,tree⟩
    · exact .inl tip
    · exact .inr ⟨y,(ok.inOut _ _).1 xy,by rwa [mark]⟩
  · intro x only parent
    rcases ok.exits.1 x with ⟨i,rfl⟩|⟨y,xy,_⟩
    · obtain ⟨w,ew,_⟩ := only
      exact H.proper _ _ ew (H.terminal i _ (.single ew))
    have hx := ok.exits.2 x ⟨y,xy,fun w hw =>
      only.unique ((ok.inOut _ _).1 hw) ((ok.inOut _ _).1 xy)⟩
    obtain ⟨a,b,u,v,n⟩ := (ok.count x).mp hx
    exact n (parent a b u v)
  · intro x y a
    rw [mark]
    rcases (ok.inOut x y).2 a with c|f
    · exact ok.clocks x y c
    · exact ⟨fun _ => f.2.2.2, fun nh => (nh f.2.2.1).elim⟩

theorem all_choices {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop)
    (t : V → ℕ) (e : V → V → Prop) :
    Choice G h t e ↔ ∃ H : Net V L, H.arc = e ∧ H.tip = G.tip ∧
      (∀ x y, reach H x y ↔ reach G x y) ∧ hybrid H = h ∧
      treeChild H ∧ reduced H ∧ timeLaw H t := by
  refine ⟨make_choice G h t e,?_⟩
  rintro ⟨H,rfl,leaf,same,rfl,tc,r,law⟩
  have ce : cover H = cover G := by
    funext x y
    simp only [cover,same]
  refine ⟨?_,?_,?_,fun _ => Iff.rfl⟩
  · intro x y c
    rw [← ce] at c
    exact law _ _ (coverArc H x y c)
  · have exits := cover_exits H tc r t law
    unfold SplitEvents at exits ⊢
    rwa [ce,leaf] at exits
  · intro x y
    refine ⟨fun c => coverArc H x y (by rwa [ce]),?_⟩
    intro a
    by_cases c : cover G x y
    · exact .inl c
    have hy := shortcut_head H x y ⟨a,by rwa [ce]⟩
    exact .inr ⟨⟨(same x y).mp (.single a),H.proper _ _ a⟩,c,hy,(law x y a).1 hy⟩

theorem independent_times {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop)
    (t u : V → ℕ) (f : ClockCover G h t) (g : ClockCover G h u) (x y : V) :
    Free G h t x y ↔ Free G h u x y := by
  by_cases p : reach G x y
  · simp only [Free,equal_times G h t f x y p,equal_times G h u g x y p]
  · simp [Free, Strict, p]

end RFOrder
