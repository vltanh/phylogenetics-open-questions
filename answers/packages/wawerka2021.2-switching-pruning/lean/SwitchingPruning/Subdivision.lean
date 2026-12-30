module

public import SwitchingPruning.Route
public import SwitchingPruning.Branch

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem supported_walk {V : Type*} {N : RankedNetwork V} {p : Switching N} {L : Set V}
    {a b : V} (h : Walk p.arc a b) (hl : Live p.arc L b) : Walk (Active p L) a b := by
  induction h with
  | nil => exact .nil _
  | cons e ht ih =>
    obtain ⟨l, hx, hw⟩ := hl
    exact .cons ⟨e, l, hx, ht.trans hw⟩ (ih ⟨l, hx, hw⟩)

theorem active_span {V : Type*} {N : RankedNetwork V} (p : Switching N) (L : Set V) :
    Span N L N.root (Active p L) := by
  refine ⟨fun _ _ h => switching_arc_subgraph p h.1, ?_, ?_, ?_,
    fun _ _ _ h e => h.1.2.symm.trans e.1.2⟩
  · rintro a b ⟨e, l, hl, hw⟩
    exact supported_walk (switching_root_walk p a) ⟨l, hl, .cons e hw⟩
  · intro l hl
    exact supported_walk (switching_root_walk p l) ⟨l, hl, .nil _⟩
  rintro a b ⟨_, l, hl, hw⟩
  exact ⟨l, hl, supported_walk hw ⟨l, hl, .nil _⟩⟩

theorem select_span {V : Type*} {N : RankedNetwork V} {L : Set V}
    {r : V} {D : V → V → Prop} (h : Span N L r D) :
    ∃ p : Switching N, ∀ u v, D u v → p.arc u v := by
  classical
  obtain ⟨q, _⟩ := respecting_switching N N.arc (fun _ _ e => e)
  let par := fun v => if hv : ∃ u, D u v then hv.choose else q.parent v
  have valid : ∀ v, v ≠ N.root → N.arc (par v) v := by
    intro v hv
    by_cases e : ∃ u, D u v
    · simpa only [par, dite_eq_left e] using h.edges _ _ e.choose_spec
    simpa only [par, dite_eq_right e] using q.valid v hv
  refine ⟨⟨par, valid⟩, ?_⟩
  intro u v e
  have ex : ∃ a, D a v := ⟨u, e⟩
  exact ⟨arc_nonroot (h.edges u v e), by
    simpa only [par, dite_eq_left ex] using h.unique _ _ _ ex.choose_spec e⟩

theorem extra_above {V : Type*} {N : RankedNetwork V} {p : Switching N} {L : Set V}
    {r : V} {D : V → V → Prop} (h : Span N L r D) (hs : ∀ u v, D u v → p.arc u v)
    {u v : V} (ha : Active p L u v) (he : ¬D u v) : Walk p.arc v r := by
  have step : ∀ a b, Walk D a b → Walk p.arc v b → Walk p.arc v a := by
    intro a b hw
    induction hw with
    | nil => exact id
    | @cons a b c e _ ih =>
      intro hvc
      have hvb := ih hvc
      have ep := hs a b e
      by_cases hb : v = b
      · subst b
        have heq := ep.2.symm.trans ha.1.2
        exact (he (heq ▸ e)).elim
      obtain ⟨w, hw, ew⟩ := hvb.last hb
      exact (ew.2.symm.trans ep.2) ▸ hw
  obtain ⟨l, hl, hw⟩ := ha.2
  exact step _ _ (h.complete l hl) hw

theorem span_switching {V : Type*} {N : RankedNetwork V} {L : Set V}
    {r : V} {D : V → V → Prop} (h : Span N L r D) (hL : Sinks N L) :
    ∃ p : Switching N, (∀ u v, D u v → Active p L u v) ∧
      ∀ u v, Active p L u v → ¬D u v → Walk p.arc v r ∧ ¬Retained p L u := by
  obtain ⟨p, hp⟩ := select_span h
  refine ⟨p, ?_, ?_⟩
  · intro u v e
    obtain ⟨l, hl, hw⟩ := h.supported _ _ e
    exact ⟨hp _ _ e, l, hl, hw.mono hp⟩
  intro u v e hn
  have hvr := extra_above h hp e hn
  refine ⟨hvr, ?_⟩
  intro hu
  obtain ⟨w, hw, ew⟩ := (retained_on_arc hL p e).mp hu
  by_cases hD : D u w
  · have hru := (h.rooted _ _ hD).mono hp
    exact selected_no_return e.1 (hvr.trans hru)
  exact hw (first_match ew.1 e.1 (extra_above h hp ew hD) hvr)

end

end SwitchingPruning
