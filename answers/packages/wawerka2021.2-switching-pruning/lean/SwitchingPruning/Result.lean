module

public import SwitchingPruning.Detection
public import SwitchingPruning.Certificate

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem transit_agrees {V : Type*} {E : V → V → Prop} {u v : V} {xs : List V}
    (hr : Route E u xs v) {c d : V → V → ℕ} (h : ∀ a b, E a b → c a b = d a b) :
    transit c u xs = transit d u xs := by
  induction xs generalizing u with
  | nil => rfl
  | cons w xs ih => rw [transit, transit, h u w hr.1, ih hr.2]

theorem fee_agrees {V : Type*} {E : V → V → Prop} {u v : V} {xs : List V}
    (hr : Route E u xs v) {c d : V → V → ℕ} (h : ∀ a b, E a b → c a b = d a b) :
    fee c xs = fee d xs := by
  cases xs with
  | nil => rfl
  | cons => rw [fee, fee, transit_agrees hr.2 h]

theorem cost_agrees {V : Type*} {E : V → V → Prop} {t : Trace V} (ht : t.legal E)
    {c d : V → V → ℕ} (h : ∀ a b, E a b → c a b = d a b) :
    t.cost c = t.cost d := by
  induction t with
  | tip => rfl
  | fork _ _ _ _ _ ha hb =>
    obtain ⟨h₁, h₂, hx, hy, _⟩ := ht
    rw [Trace.cost, Trace.cost, fee_agrees hx h, fee_agrees hy h, ha h₁, hb h₂]

theorem run_spec {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (g : Gene V) :
    ∃ t : Trace V, t.gene = g ∧ t.legal N.arc ∧ run i g = some (t.budget N L) ∧
      ∀ s : Trace V, s.gene = g → s.legal N.arc → t.budget N L ≤ s.budget N L := by
  obtain ⟨p, _⟩ := respecting_switching N N.arc (fun _ _ h => h)
  obtain ⟨s, hg, hs⟩ := trace_exists p g
  have h : Score N.arc (charges i) g (s.cost (charges i)) :=
    ⟨s, hg, trace_mono hs (fun _ _ he => switching_arc_subgraph p he), rfl⟩
  obtain ⟨n, hn, _⟩ := optimum_le h
  obtain ⟨⟨t, ht, hl, rfl⟩, hmin⟩ := optimum_attained hn
  have adj := hi.2.2.1
  have hm := hi.2.2.2.2.1
  have ho := hi.2.2.2.2.2.1
  have hc := cost_agrees hl (charges_correct hi)
  refine ⟨t, ht, hl, ?_, ?_⟩
  · unfold run Trace.budget
    rw [value_spec _ _ adj hm ho, hn, hc, ht]
    rfl
  intro x hx he
  have hle := hmin (x.cost (charges i)) ⟨x, hx, he, rfl⟩
  rw [hc, cost_agrees he (charges_correct hi)] at hle
  unfold Trace.budget
  rw [hx, ht]
  omega

theorem lower_bound {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) (g : Gene V) (hl : g.labels L) :
    ∃ z : ℤ, run i g = some z ∧ ∀ p : Switching N,
      ∃! t : Trace V, t.gene = g ∧ t.legal p.arc ∧ z ≤ t.budget N L ∧ t.budget N L ≤ t.dc p L := by
  obtain ⟨s, _, _, hrun, hmin⟩ := run_spec hi g
  refine ⟨s.budget N L, hrun, ?_⟩
  intro p
  obtain ⟨t, ht, he⟩ := trace_exists p g
  refine ⟨t, ⟨ht, he, hmin t ht (trace_mono he (fun _ _ h => switching_arc_subgraph p h)),
    (switching_bound hs he (ht.symm ▸ hl)).1⟩, ?_⟩
  rintro u ⟨hu, hu', _⟩
  exact trace_unique hu' he (hu.trans ht.symm)

theorem tight_iff {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) (g : Gene V) (hl : g.labels L) :
    (∃ p : Switching N, ∃ t : Trace V, t.gene = g ∧ t.legal p.arc ∧ run i g = some (t.dc p L)) ↔
      ∃ t : Trace V, t.gene = g ∧ t.legal N.arc ∧ run i g = some (t.budget N L) ∧
        Reaches N L (t.tightArc N L) := by
  constructor
  · rintro ⟨p, t, ht, he, hrun⟩
    have he' := trace_mono he (fun _ _ h => switching_arc_subgraph p h)
    have hL : t.gene.labels L := ht.symm ▸ hl
    obtain ⟨s, _, _, h, hmin⟩ := run_spec hi g
    have heq := Option.some.inj (hrun.symm.trans h)
    have htight := le_antisymm (switching_bound hs he hL).1 (heq.symm ▸ hmin t ht he')
    exact ⟨t, ht, he', by rw [htight, hrun], (exact_certificate hs he' hL).mpr ⟨p, he, htight⟩⟩
  rintro ⟨t, ht, he, hrun, h⟩
  obtain ⟨p, hp, hh⟩ := (exact_certificate hs he (ht.symm ▸ hl)).mp h
  exact ⟨p, t, ht, hp, by rw [← hh, hrun]⟩

theorem inside_used {V : Type*} (t : Trace V) : t.inside ⊆ t.used := by
  induction t with
  | tip => exact fun _ h => h
  | fork _ _ _ _ _ ha hb =>
    intro e h
    simp only [Trace.inside, Trace.used, List.mem_append] at h ⊢
    rcases h with ((hx | hy) | hx) | hy
    · exact Or.inl (Or.inl (Or.inl (List.mem_of_mem_tail hx)))
    · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_tail hy)))
    · exact Or.inl (Or.inr (ha hx))
    exact Or.inr (hb hy)

theorem accept_spec {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) {t : Trace V} (ht : t.legal N.arc) :
    (fun a b => N.arc a b ∧ accept (charges i) t a b = true) = t.tightArc N L := by
  funext a b
  apply propext
  simp only [accept, Bool.and_eq_true, List.all_eq_true, Prod.forall, decide_eq_true_eq, Trace.tightArc]
  have eq : ∀ u v, (u, v) ∈ t.inside → charges i u v = flag N L u v :=
    fun u v hm => charges_correct hi u v (trace_used ht u v (inside_used t hm))
  constructor
  · rintro ⟨he, ha, hb⟩
    exact ⟨he, fun u h => ha u b h rfl, fun w h hf => hb a w h rfl ((eq a w h).trans hf)⟩
  rintro ⟨he, ha, hb⟩
  refine ⟨he, ?_, ?_⟩
  · rintro u v h rfl
    exact ha u h
  rintro u v h rfl hf
  exact hb v h ((eq u v h).symm.trans hf)

theorem certify_spec {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (hs : Sinks N L) {t : Trace V} (ht : t.legal N.arc)
    (hl : t.gene.labels L) : certify i t = true ↔
      ∃ p : Switching N, t.legal p.arc ∧ t.budget N L = t.dc p L := by
  simp only [certify, List.all_eq_true, hi.2.1, reachable_correct hi, accept_spec hi ht]
  exact exact_certificate hs ht hl

end

end SwitchingPruning
