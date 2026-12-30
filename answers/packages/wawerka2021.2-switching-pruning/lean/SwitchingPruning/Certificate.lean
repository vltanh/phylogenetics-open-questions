module

public import SwitchingPruning.Bounds

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem route_used {V : Type*} {E : V → V → Prop} {u v : V} {xs : List V}
    (h : Route E u xs v) : ∀ a b, (a, b) ∈ Pairs u xs → E a b := by
  induction xs generalizing u with
  | nil => simp [Pairs]
  | cons w xs ih =>
    intro a b hm
    simp only [Pairs, List.mem_cons, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ | ht := hm
    · exact h.1
    exact ih h.2 a b ht

theorem trace_used {V : Type*} {E : V → V → Prop} {t : Trace V} (ht : t.legal E) :
    ∀ a b, (a, b) ∈ t.used → E a b := by
  induction t with
  | tip => simp [Trace.used]
  | fork r xs a ys b ha hb =>
    obtain ⟨h₁, h₂, hx, hy, _⟩ := ht
    intro u v hm
    simp only [Trace.used, List.mem_append] at hm
    rcases hm with ((hx' | hy') | ha') | hb'
    · exact route_used hx u v hx'
    · exact route_used hy u v hy'
    · exact ha h₁ u v ha'
    exact hb h₂ u v hb'

theorem forced_route {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {u v : V} {xs : List V} (h : Route N.arc u xs v) (hl : Live p.arc L v)
    (hf : ∀ a b, (a, b) ∈ Pairs u xs → ∀ c, Active p L c b → a = c) :
    Route p.arc u xs v := by
  induction xs generalizing u with
  | nil => exact h
  | cons w xs ih =>
    have hr := ih h.2 (fun a b he => hf a b (by simp [Pairs, he]))
    have hv := arc_nonroot h.1
    exact ⟨⟨hv, (hf u w (by simp [Pairs]) (p.parent w) ⟨⟨hv, rfl⟩, route_live hr hl⟩).symm⟩, hr⟩

theorem forced_trace {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (ht : t.legal N.arc) (hl : t.gene.labels L)
    (hf : ∀ a b, (a, b) ∈ t.used → ∀ c, Active p L c b → a = c) :
    t.legal p.arc := by
  induction t with
  | tip => trivial
  | fork r xs a ys b ha hb =>
    obtain ⟨h₁, h₂, hx, hy, hs⟩ := ht
    simp only [Trace.used, List.mem_append] at hf
    have h₁' := ha h₁ hl.1 (fun u v hm => hf u v (by tauto))
    have h₂' := hb h₂ hl.2 (fun u v hm => hf u v (by tauto))
    exact ⟨h₁', h₂', forced_route hx (trace_retained h₁' hl.1).1 (fun u v hm => hf u v (by tauto)),
      forced_route hy (trace_retained h₂' hl.2).1 (fun u v hm => hf u v (by tauto)), hs⟩

theorem exact_certificate {V : Type*} {N : RankedNetwork V} {L : Set V} {t : Trace V}
    (hs : Sinks N L) (ht : t.legal N.arc) (hl : t.gene.labels L) :
    Reaches N L (t.tightArc N L) ↔
      ∃ p : Switching N, t.legal p.arc ∧ t.budget N L = t.dc p L := by
  rw [allowed_iff N L _ (fun _ _ h => h.1)]
  constructor
  · rintro ⟨p, hp⟩
    have he : t.legal p.arc := forced_trace ht hl (fun a b hm c h => (hp c b h).2.1 a hm)
    refine ⟨p, he, (switching_bound hs he hl).2.mpr ?_⟩
    rintro u v hm hf ⟨w, hw, h⟩
    exact hw ((hp u w h).2.2 v hm hf)
  · rintro ⟨p, hp, he⟩
    have htight := (switching_bound hs hp hl).2.mp he
    refine ⟨p, ?_⟩
    intro u v h
    refine ⟨switching_arc_subgraph p h.1, ?_, ?_⟩
    · intro a hm
      exact (trace_used hp a v hm).2.symm.trans h.1.2
    intro w hm hf
    exact Classical.byContradiction fun hne => htight u w hm hf ⟨v, hne, h⟩

end

end SwitchingPruning
