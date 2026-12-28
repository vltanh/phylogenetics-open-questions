module

public import SwitchingPruning.Subdivision
public import SwitchingPruning.Result

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem span_trace {V : Type*} {N : RankedNetwork V} {L : Set V} {r : V}
    {D : V → V → Prop} (h : Span N L r D) (g : Gene V) (hl : g.labels L) :
    ∃ t : Trace V, t.gene = g ∧ t.legal D ∧ Walk D r t.top := by
  induction g with
  | tip x => exact ⟨.tip x, rfl, trivial, h.complete x hl⟩
  | fork g j hg hj =>
    obtain ⟨a, he, ha, hr⟩ := hg hl.1
    obtain ⟨b, he', hb, hr'⟩ := hj hl.2
    obtain ⟨_, hx⟩ := route_of_walk hr
    obtain ⟨_, hy⟩ := route_of_walk hr'
    obtain ⟨u, xs, ys, hxs, hys, hs⟩ := split_exists hx hy
    refine ⟨.fork u xs a ys b, by simp [Trace.gene, he, he'], ⟨ha, hb, hxs, hys, hs⟩, ?_⟩
    cases xs with
    | nil =>
      change u = a.top at hxs
      exact hxs.symm ▸ hr
    | cons => exact h.rooted _ _ hxs.1

theorem span_bound {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) (g : Gene V) (hl : g.labels L)
    {r : V} {D : V → V → Prop} (h : Span N L r D) :
    ∃ z : ℤ, run i g = some z ∧ ∃! t : Trace V, t.gene = g ∧ t.legal D ∧
      z ≤ (t.cost (fun u v => bit (∃ w, w ≠ v ∧ D u w)) : ℤ) - g.edges := by
  obtain ⟨p, hp, hextra⟩ := span_switching h hs
  obtain ⟨t, hg, ht, _⟩ := span_trace h g hl
  have hp' : ∀ u v, D u v → p.arc u v := fun u v e => (hp u v e).1
  have ht' := trace_mono ht hp'
  obtain ⟨z, hz, hle⟩ := lower_bound hi hs g hl
  obtain ⟨s, ⟨he, he', hlow, hhigh⟩, _⟩ := hle p
  have heq := trace_unique he' ht' (he.trans hg.symm)
  subst s
  have hc : ∀ u v, D u v → charge p L u v = bit (∃ w, w ≠ v ∧ D u w) := by
    intro u v e
    apply congrArg bit
    apply propext
    constructor
    · rintro ⟨w, hw, ha⟩
      refine ⟨w, hw, ?_⟩
      by_contra hn
      have hru := (h.rooted _ _ e).mono hp'
      exact selected_no_return ha.1 (((hextra u w ha hn).1).trans hru)
    rintro ⟨w, hw, hD⟩
    exact ⟨w, hw, hp _ _ hD⟩
  refine ⟨z, hz, t, ⟨hg, ht, ?_⟩, ?_⟩
  · have hbound := le_trans hlow hhigh
    unfold Trace.dc at hbound
    rw [display_cost hs ht' (hg.symm ▸ hl), cost_agrees ht hc, hg] at hbound
    exact hbound
  rintro x ⟨hx, he, _⟩
  exact trace_unique (trace_mono he hp') ht' (hx.trans hg.symm)

end

end SwitchingPruning
