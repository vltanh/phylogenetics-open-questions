module

public import TriangleRegions.Closure

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

theorem boundary_iff {X : Type} [TopologicalSpace X] {domain test : X → Prop}
    (openNo : ∀ p, domain p → ¬ test p → ∀ᶠ q in 𝓝 p, ¬ test q) (p : X) :
    boundary domain test p ↔ domain p ∧ test p ∧ ∃ᶠ q in 𝓝 p, domain q ∧ ¬ test q := by
  simp only [boundary,mem_closure_iff_frequently,mem_ofPred_eq]
  constructor
  · rintro ⟨v,y,n⟩
    refine ⟨v,?_,n⟩
    by_contra a
    obtain ⟨q,⟨_,b⟩,c⟩ := (y.and_eventually (openNo p v a)).exists
    exact c b
  rintro ⟨v,y,n⟩
  exact ⟨v,frequently_iff.mpr fun h => ⟨p,mem_of_mem_nhds h,v,y⟩,n⟩

theorem Ratio.mixed.nonzero {v : Ratio} (h : v.mixed) : v ≠ (0,0,0) := by
  rintro rfl
  simp [mixed,a,b] at h

namespace Values

variable {d : Values} {m : Mode}

theorem swappedY (e : Values) :
    e.swapY.ratios = (e.ratios.a,-e.ratios.u,-e.ratios.b) := by
  change (e.xy/(e.y*e.x)-1,e.yz/(e.y*e.z)-1,1-e.xz/(e.x*e.z)) =
    (e.xy/(e.x*e.y)-1,-(1-e.yz/(e.y*e.z)),-(e.xz/(e.x*e.z)-1))
  rw [mul_comm e.y e.x,neg_sub,neg_sub]

theorem swappedZ (e : Values) :
    e.swapZ.ratios = (-e.ratios.u,e.ratios.b,-e.ratios.a) := by
  change (e.yz/(e.z*e.y)-1,e.xz/(e.z*e.x)-1,1-e.xy/(e.y*e.x)) =
    (-(1-e.yz/(e.y*e.z)),e.xz/(e.x*e.z)-1,-(e.xy/(e.x*e.y)-1))
  rw [mul_comm e.z e.y,mul_comm e.z e.x,mul_comm e.y e.x,neg_sub,neg_sub]

theorem pos.swapY (h : d.pos) : d.swapY.pos :=
  ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩

theorem pos.swapZ (h : d.pos) : d.swapZ.pos :=
  ⟨h.2.2.1,h.2.1,h.1,h.2.2.2.2.2,h.2.2.2.2.1,h.2.2.2.1⟩

theorem attainable.mixed (h : d.attainable m) :
    d.swapY.ratios.mixed ∧ d.swapZ.ratios.mixed := by
  obtain ⟨p,h,rfl⟩ := h
  have lt := sub_pos.mp (show 0 < p.observe.ratios.u from h.chart.1.2.1.1.1.1)
  change p.observe.yz / (p.observe.y*p.observe.z) < 1 at lt
  refine ⟨Or.inr (sub_neg.mpr lt),Or.inl ?_⟩
  change p.observe.yz/(p.observe.z*p.observe.y)-1 < 0
  rw [mul_comm]
  exact sub_neg.mpr lt

theorem attainable.envelope (h : d.attainable .closed)
    (no : ¬ d.attainable .allowed) :
    ∃ r, d.feasible r .closed ∧ (collision d.face r ∨ d.foldX r) := by
  obtain ⟨r,s⟩ := (chart _ _).mp h
  refine ⟨r,s,?_⟩
  by_contra! sep
  obtain ⟨t,k⟩ := (s.perturb sep.1 sep.2).exists
  exact no ((chart _ _).mpr ⟨t,k.allowed⟩)

theorem attainable.collision (h : d.attainable .closed)
    (no : ¬ d.attainable .allowed) (mix : d.ratios.mixed) :
    ∃ r, d.feasible r .closed ∧ collision d.face r := by
  obtain ⟨r,s,a|b⟩ := h.envelope no
  · exact ⟨r,s,a⟩
  exact (s.2.1.1.unmixed b.2 mix).elim

end Values

namespace Params

variable {p : Params}

theorem valid.mixed (h : p.valid .allowed) :
    p.observe.swapY.ratios.mixed ∧ p.observe.swapZ.ratios.mixed :=
  Values.attainable.mixed (m:=.allowed) ⟨p,h,rfl⟩

theorem confused (p : Params) :
    ¬ identifiable p ↔ p.observe.swapY.attainable .allowed ∨
      p.observe.swapZ.attainable .allowed := by
  unfold identifiable
  tauto

theorem open_confusion (p : Params) (h : p.valid .allowed) (n : ¬ identifiable p) :
    ∀ᶠ q in 𝓝 p, ¬ identifiable q := by
  rcases (confused p).mp n with y|z
  · have c := (Values.swapY_continuous.comp observe_continuous).continuousAt (x:=p)
    exact (c.eventually (y.near h.mixed.1)).mono fun q t => (confused q).mpr (.inl t)
  have c := (Values.swapZ_continuous.comp observe_continuous).continuousAt (x:=p)
  exact (c.eventually (z.near h.mixed.2)).mono fun q t => (confused q).mpr (.inr t)

theorem valid.liftable (h : p.valid .allowed)
    (rise : ∃ᶠ t in 𝓝 p.cycle.odds, p.observe.feasible t .strict)
    {T : Values → Prop} (freq : ∃ᶠ e in 𝓝 p.observe, T e) :
    ∃ᶠ q in 𝓝 p, q.valid .allowed ∧ T q.observe := by
  rw [frequently_iff]
  intro U hU
  obtain ⟨V,sub,op,hV⟩ := mem_nhds_iff.mp hU
  obtain ⟨s,e⟩ := h.chart
  have c : ContinuousAt (fun r => p.observe.lift r) p.cycle.odds :=
    s.cont.comp_of_eq (x:=p.cycle.odds) (f:=fun r => (p.observe,r)) (by fun_prop) rfl
  have z : ∀ᶠ r in 𝓝 p.cycle.odds, p.observe.lift r ∈ V :=
    c.eventually (eventually_mem_set.mpr (op.mem_nhds (show p.observe.lift p.cycle.odds ∈ V by rw [e]; exact hV)))
  obtain ⟨r,k,mem⟩ := (rise.and_eventually z).exists
  have a : ContinuousAt (fun d : Values => d.lift r) p.observe :=
    k.cont.comp_of_eq (x:=p.observe) (f:=fun d => (d,r)) (by fun_prop) rfl
  have t : ∀ᶠ d in 𝓝 p.observe, d.lift r ∈ U := a.eventually (eventually_mem_set.mpr
    (show U ∈ 𝓝 (p.observe.lift r) from mem_nhds_iff.mpr ⟨V,sub,op,mem⟩))
  obtain ⟨d,hd,hr,hk⟩ := (freq.and_eventually (t.and k.near)).exists
  exact ⟨d.lift r,hr,hk.allowed.lift_valid,by rw [hk.inverse.1]; exact hd⟩

theorem valid.pullback (h : p.valid .allowed) (mix : p.observe.ratios.mixed)
    {T : Values → Prop} (freq : ∃ᶠ e in 𝓝 p.observe, T e) :
    ∃ᶠ q in 𝓝 p, q.valid .allowed ∧ T q.observe :=
  h.liftable (h.chart.1.allowed_rise mix) freq

end Params

theorem rival_limit {p : Params} (h : p.valid .allowed) :
    (∃ᶠ q in 𝓝 p, q.valid .allowed ∧ ¬ identifiable q) ↔
      p.observe.swapY.attainable .closed ∨ p.observe.swapZ.attainable .closed := by
  have y := (Values.limit_iff h.pos.swapY h.mixed.1.nonzero)
  have z := (Values.limit_iff h.pos.swapZ h.mixed.2.nonzero)
  simp only [mem_closure_iff_frequently,mem_ofPred_eq] at y z
  simp only [Params.confused,and_or_left,frequently_or_distrib]
  constructor
  · rintro (a|b)
    · exact Or.inl (y.mp ((Values.swapY_continuous.comp
        Params.observe_continuous).continuousAt.tendsto.frequently (a.mono fun _ s => s.2)))
    exact Or.inr (z.mp ((Values.swapZ_continuous.comp
      Params.observe_continuous).continuousAt.tendsto.frequently (b.mono fun _ s => s.2)))
  rintro (a|b)
  · apply Or.inl
    apply h.pullback a.mixed.1 (T:=fun d => d.swapY.attainable .allowed)
    exact (Values.swapY_continuous.continuousAt (x:=p.observe.swapY)).tendsto.frequently
      (p:=fun d => d.swapY.attainable .allowed) (y.mpr a)
  apply Or.inr
  apply h.pullback b.mixed.2 (T:=fun d => d.swapZ.attainable .allowed)
  exact (Values.swapZ_continuous.continuousAt (x:=p.observe.swapZ)).tendsto.frequently
    (p:=fun d => d.swapZ.attainable .allowed) (z.mpr b)

theorem parameter_frontier (p : Params) :
    boundary (fun q : Params => q.valid .allowed) identifiable p ↔
      p.valid .allowed ∧ identifiable p ∧
        (p.observe.swapY.attainable .closed ∨ p.observe.swapZ.attainable .closed) := by
  rw [boundary_iff Params.open_confusion]
  exact and_congr_right fun h => and_congr_right' (rival_limit h)

theorem parameter_collision {p : Params}
    (h : boundary (fun q : Params => q.valid .allowed) identifiable p) :
    (∃ r, p.observe.swapY.feasible r .closed ∧ collision p.observe.swapY.face r) ∨
      (∃ r, p.observe.swapZ.feasible r .closed ∧ collision p.observe.swapZ.face r) := by
  obtain ⟨v,id,y|z⟩ := (parameter_frontier p).mp h
  · exact .inl (y.collision id.1 v.mixed.1)
  exact .inr (z.collision id.2 v.mixed.2)

end TriangleRegions
