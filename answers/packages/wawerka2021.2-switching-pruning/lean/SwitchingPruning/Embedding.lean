module

public import SwitchingPruning.Route
public import SwitchingPruning.Branch

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem trace_exists {V : Type*} {N : RankedNetwork V} (p : Switching N) (g : Gene V) :
    ∃ t : Trace V, t.gene = g ∧ t.legal p.arc := by
  induction g with
  | tip x => exact ⟨.tip x, rfl, trivial⟩
  | fork _ _ ha hb =>
    obtain ⟨a, rfl, h₁⟩ := ha
    obtain ⟨b, rfl, h₂⟩ := hb
    obtain ⟨_, hx⟩ := route_of_walk (switching_root_walk p a.top)
    obtain ⟨_, hy⟩ := route_of_walk (switching_root_walk p b.top)
    obtain ⟨u, xs, ys, hxs, hys, hs⟩ := split_exists hx hy
    exact ⟨.fork u xs a ys b, rfl, h₁, h₂, hxs, hys, hs⟩

theorem trace_unique {V : Type*} {N : RankedNetwork V} {p : Switching N} {s t : Trace V}
    (hs : s.legal p.arc) (ht : t.legal p.arc) (he : s.gene = t.gene) : s = t := by
  induction s generalizing t with
  | tip x => cases t <;> simp_all only [Trace.gene, Gene.tip.injEq, reduceCtorEq]
  | fork u xs a ys b ha hb =>
    cases t with
    | tip => simp [Trace.gene] at he
    | fork v as c bs d =>
      simp only [Trace.gene, Gene.fork.injEq] at he
      obtain rfl := ha hs.1 ht.1 he.1
      obtain rfl := hb hs.2.1 ht.2.1 he.2
      obtain ⟨_, _, hxs, hys, h⟩ := hs
      obtain ⟨_, _, has, hbs, h'⟩ := ht
      have hu := (split_iff_lca hxs hys).mp h
      have hv := (split_iff_lca has hbs).mp h'
      have huv := hv.2.2 u hu.1 hu.2.1
      have hvu := hu.2.2 v hv.1 hv.2.1
      have heq := (selected_order huv).2 (selected_order hvu).1
      subst v
      rw [selected_unique hxs has, selected_unique hys hbs]

theorem trace_mono {V : Type*} {E D : V → V → Prop} {t : Trace V}
    (ht : t.legal E) (hp : ∀ a b, E a b → D a b) : t.legal D := by
  induction t with
  | tip => trivial
  | fork u xs a ys b ha hb =>
    obtain ⟨h₁, h₂, hx, hy, hs⟩ := ht
    exact ⟨ha h₁, hb h₂, route_mono hx (fun a b _ => hp a b),
      route_mono hy (fun a b _ => hp a b), hs⟩

theorem route_live {V : Type*} {E : V → V → Prop} {L : Set V} {u v : V} {xs : List V}
    (h : Route E u xs v) (hl : Live E L v) : Live E L u := by
  obtain ⟨l, hl, hw⟩ := hl
  exact ⟨l, hl, (route_walk h).trans hw⟩

theorem trace_retained {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (ht : t.legal p.arc) (hl : t.gene.labels L) :
    Live p.arc L t.top ∧ Retained p L t.top := by
  induction t with
  | tip x => exact ⟨⟨x, hl, .nil _⟩, Or.inl hl⟩
  | fork u xs a ys b ha hb =>
    obtain ⟨h₁, h₂, hx, hy, hs⟩ := ht
    obtain ⟨hla, hra⟩ := ha h₁ hl.1
    obtain ⟨hlb, hrb⟩ := hb h₂ hl.2
    refine ⟨route_live hx hla, ?_⟩
    change Retained p L u
    cases xs with
    | nil =>
      change u = a.top at hx
      exact hx.symm ▸ hra
    | cons x xs =>
      cases ys with
      | nil =>
        change u = b.top at hy
        exact hy.symm ▸ hrb
      | cons y ys =>
        have hne : y ≠ x := by
          rintro rfl
          simp [Split] at hs
        exact Or.inr ⟨x, ⟨hx.1, route_live hx.2 hla⟩, y, hne, hy.1, route_live hy.2 hlb⟩

theorem transit_compressed {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    (hs : Sinks N L) {u w : V} {xs : List V} (h : Route p.arc u xs w)
    (hl : Live p.arc L w) (hr : Retained p L w) :
    1 + transit (charge p L) u xs = compressed p L (u :: xs) := by
  classical
  induction xs generalizing u with
  | nil =>
    change u = w at h
    subst u
    simp [transit, compressed, hr]
  | cons v xs ih =>
    have he := retained_on_arc hs p (show Active p L u v from ⟨h.1, route_live h.2 hl⟩)
    have hi := ih h.2
    unfold compressed at hi
    by_cases hu : Retained p L u
    · simp [transit, compressed, charge, bit, hu, he.mp hu]
      omega
    have ho := mt he.mpr hu
    simp [transit, compressed, charge, bit, hu, ho, hi]

theorem fee_compressed {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    (hs : Sinks N L) {u w : V} {xs : List V} (h : Route p.arc u xs w)
    (hl : Live p.arc L w) (hr : Retained p L w) :
    fee (charge p L) xs = compressed p L xs := by
  cases xs with
  | nil => simp [fee, compressed]
  | cons => exact transit_compressed hs h.2 hl hr

theorem display_cost {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (hs : Sinks N L) (ht : t.legal p.arc) (hl : t.gene.labels L) :
    t.display p L = t.cost (charge p L) := by
  induction t with
  | tip => rfl
  | fork u xs a ys b ha hb =>
    obtain ⟨h₁, h₂, hx, hy, _⟩ := ht
    obtain ⟨hla, hra⟩ := trace_retained h₁ hl.1
    obtain ⟨hlb, hrb⟩ := trace_retained h₂ hl.2
    rw [Trace.display, Trace.cost, ha h₁ hl.1, hb h₂ hl.2,
      fee_compressed hs hx hla hra, fee_compressed hs hy hlb hrb]

end

end SwitchingPruning
