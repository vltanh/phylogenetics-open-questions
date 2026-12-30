module

public import SwitchingPruning.ScenarioDefs
public import SwitchingPruning.Allowed

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem route_walk {V : Type*} {E : V → V → Prop} {u w : V} {xs : List V}
    (h : Route E u xs w) : Walk E u w := by
  induction xs generalizing u with
  | nil =>
    change u = w at h
    subst u
    exact .nil _
  | cons v xs ih =>
    exact .cons h.1 (ih h.2)

theorem route_mono {V : Type*} {E D : V → V → Prop}
    {u w : V} {xs : List V} (h : Route E u xs w)
    (hp : ∀ a b, (a, b) ∈ Pairs u xs → E a b → D a b) : Route D u xs w := by
  induction xs generalizing u with
  | nil => exact h
  | cons v xs ih =>
    exact ⟨hp u v (by simp [Pairs]) h.1, ih h.2 (fun a b h => hp a b (by simp [Pairs, h]))⟩

theorem route_of_walk {V : Type*} {E : V → V → Prop} {u w : V}
    (h : Walk E u w) : ∃ xs, Route E u xs w := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | @cons a b c e _ ih =>
    obtain ⟨xs, hr⟩ := ih
    exact ⟨b :: xs, e, hr⟩

theorem selected_order {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v : V} (h : Walk p.arc u v) :
    N.rank u ≤ N.rank v ∧ (N.rank v ≤ N.rank u → u = v) := by
  exact walk_order (h.mono fun _ _ e => switching_arc_subgraph p e)

theorem selected_no_return {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v : V} (h : p.arc u v) : ¬Walk p.arc v u := by
  intro hw
  exact (not_lt_of_ge (selected_order hw).1) (N.increases u v (switching_arc_subgraph p h))

theorem compare_ancestors {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v w : V} (ha : Walk p.arc u w) (hb : Walk p.arc v w)
    (h : N.rank u ≤ N.rank v) : Walk p.arc u v := by
  have aux : ∀ k, ∀ z, N.rank z = k → Walk p.arc u z → Walk p.arc v z → Walk p.arc u v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro z hz hu hv
      by_cases heb : v = z
      · exact heb.symm ▸ hu
      have hea : u ≠ z := fun he => heb ((selected_order hv).2 (he ▸ h))
      obtain ⟨x, hx, ex⟩ := hu.last hea
      obtain ⟨y, hy, ey⟩ := hv.last heb
      have he : x = y := ex.2.symm.trans ey.2
      subst y
      have hlt : N.rank x < k := hz ▸ N.increases x z (switching_arc_subgraph p ex)
      exact ih _ hlt x rfl hx hy
  exact aux _ _ rfl ha hb

theorem first_match {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v w z : V} (hv : p.arc u v) (hw : p.arc u w)
    (ha : Walk p.arc v z) (hb : Walk p.arc w z) : v = w := by
  by_contra hne
  rcases le_total (N.rank v) (N.rank w) with h | h
  · obtain ⟨x, hax, ex⟩ := (compare_ancestors ha hb h).last hne
    exact selected_no_return hv ((ex.2.symm.trans hw.2) ▸ hax)
  obtain ⟨x, hbx, ex⟩ := (compare_ancestors hb ha h).last (Ne.symm hne)
  exact selected_no_return hw ((ex.2.symm.trans hv.2) ▸ hbx)

theorem selected_unique {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v : V} {xs ys : List V} (hx : Route p.arc u xs v) (hy : Route p.arc u ys v) :
    xs = ys := by
  induction xs generalizing u ys with
  | nil =>
    change u = v at hx
    subst u
    cases ys with
    | nil => rfl
    | cons => exact (selected_no_return hy.1 (route_walk hy.2)).elim
  | cons a xs ih =>
    cases ys with
    | nil =>
      change u = v at hy
      subst u
      exact (selected_no_return hx.1 (route_walk hx.2)).elim
    | cons b ys =>
      have he := first_match hx.1 hy.1 (route_walk hx.2) (route_walk hy.2)
      subst b
      exact congrArg (List.cons a) (ih hx.2 hy.2)

theorem split_iff_lca {V : Type*} {N : RankedNetwork V} {p : Switching N}
    {u v w : V} {xs ys : List V} (ha : Route p.arc u xs v) (hb : Route p.arc u ys w) :
    Split xs.head? ys.head? ↔ LCA p u v w := by
  constructor
  · intro h
    refine ⟨route_walk ha, route_walk hb, ?_⟩
    intro z hz hz'
    cases xs with
    | nil =>
      change u = v at ha
      exact ha.symm ▸ hz
    | cons x xs =>
      cases ys with
      | nil =>
        change u = w at hb
        exact hb.symm ▸ hz'
      | cons y ys =>
        rcases le_or_gt (N.rank z) (N.rank u) with hle | hgt
        · exact compare_ancestors hz (route_walk ha) hle
        have hw := compare_ancestors (route_walk ha) hz hgt.le
        cases hw with
        | nil => exact .nil _
        | @cons _ s _ e hzs =>
          have he := first_match ha.1 e (route_walk ha.2) (hzs.trans hz)
          have he' := first_match hb.1 e (route_walk hb.2) (hzs.trans hz')
          subst x y
          simp [Split] at h
  · intro h
    cases xs with
    | nil => exact Or.inl rfl
    | cons x xs =>
      cases ys with
      | nil => exact Or.inr (Or.inl rfl)
      | cons y ys =>
        refine Or.inr (Or.inr ?_)
        intro he
        have he' : x = y := Option.some.inj he
        subst y
        exact selected_no_return ha.1 (h.2.2 x (route_walk ha.2) (route_walk hb.2))

theorem split_exists {V : Type*} {E : V → V → Prop} {u v w : V}
    {xs ys : List V} (ha : Route E u xs v) (hb : Route E u ys w) :
    ∃ a as bs, Route E a as v ∧ Route E a bs w ∧ Split as.head? bs.head? := by
  induction xs generalizing u ys with
  | nil => exact ⟨u, [], ys, ha, hb, Or.inl rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨u, x :: xs, [], ha, hb, Or.inr (Or.inl rfl)⟩
    | cons y ys =>
      by_cases he : x = y
      · subst y
        exact ih ha.2 hb.2
      exact ⟨u, x :: xs, y :: ys, ha, hb, Or.inr (Or.inr fun h => he (Option.some.inj h))⟩

end

end SwitchingPruning
