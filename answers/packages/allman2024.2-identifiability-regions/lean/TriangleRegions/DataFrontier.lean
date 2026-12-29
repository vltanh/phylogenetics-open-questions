module

public import TriangleRegions.LargeSection
public import TriangleRegions.ImageInterior
public import TriangleRegions.Weights

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical
open Filter Set Topology

variable {E : Type} [TopologicalSpace E]

theorem rival_frontier (e : E) (p : Params) (h : p.valid .allowed)
    (T : Set (E × Values)) (mix : ∀ z ∈ T, z.2.ratios.mixed) :
    boundary (fun z : E × Params => z.2.valid .allowed)
      (fun z => (z.1,z.2.observe) ∉ T) (e,p) ↔ (e,p.observe) ∈ frontier T := by
  apply context_test (domain:=fun p : Params => p.valid .allowed) e T h
    Params.observe_continuous.continuousAt
  intro j
  have k := h.chart.1
  have i : p.observe.ratios.E₁ p.cycle.odds ≠ 0 ∨ p.observe.ratios.E₂ p.cycle.odds ≠ 0 := by
    by_contra! u
    obtain ⟨a,b⟩ := Ratio.upper_corner k.2.1.1 u.1 u.2
    have v := k.2.1.1.1.1
    have r := k.2.1.1.2.1
    have w : 0 < p.observe.ratios.T p.cycle.odds := by unfold Ratio.T; positivity
    have x : 0 < p.observe.ratios.a := pos_of_mul_pos_left (a.symm ▸ v) w.le
    have y : 0 < p.observe.ratios.b := pos_of_mul_pos_left (by rw [b]; positivity) w.le
    have c : ContinuousAt (fun z : E × Values => z.2.ratios) (e,p.observe) :=
      h.pos.cont.comp_of_eq continuousAt_snd rfl
    have pos : ∀ᶠ z in 𝓝 (e,p.observe), 0 < z.2.ratios.a ∧ 0 < z.2.ratios.b := by
      rw [eventually_and]
      exact ⟨positive_near x c.fst,positive_near y c.snd.fst⟩
    obtain ⟨z,t,g,n⟩ := ((mem_closure_iff_frequently.mp j).and_eventually pos).exists
    exact (mix z t).elim g.not_gt n.not_gt
  exact fun _ freq => h.liftable (k.single_rise i) freq

namespace Profile

theorem unbounded_frontier (Y Z : E → Set Weight)
    (y : ∀ e, ∀ w ∈ Y e, w.positive) (z : ∀ e, ∀ w ∈ Z e, w.positive)
    (e : E) (p : Params) (h : p.valid .allowed) :
    boundary (fun q : E × Params => q.2.valid .allowed) (identifiableAt Y Z) (e,p) ↔
      (e,p.observe) ∈ frontier {q : E × Values | contest Y Z q.1 q.2} := by
  apply rival_frontier e p h {q : E × Values | contest Y Z q.1 q.2}
  rintro ⟨b,d⟩ (⟨w,a,t⟩|⟨w,a,t⟩)
  · exact (Weight.scale_mixed (y _ w a) t).1
  exact (Weight.scale_mixed (z _ w a) t).2

end Profile

namespace Small

theorem aboveS_frontier (e : E) (p : Input) (h : p.valid) (T : Set (E × Point)) :
    boundary (fun z : E × Input => z.2.valid)
      (fun z => (z.1,z.2.aboveS) ∉ T) (e,p) ↔ (e,p.aboveS) ∈ frontier T :=
  context_test e T h h.contS (fun _ => covers_of_section h.sectionS)

theorem aboveA_frontier (e : E) (p : Input) (h : p.valid) (T : Set (E × Point)) :
    boundary (fun z : E × Input => z.2.valid)
      (fun z => (z.1,z.2.aboveA) ∉ T) (e,p) ↔ (e,p.aboveA) ∈ frontier T :=
  context_test e T h h.contA (fun _ => covers_of_section h.sectionA)

theorem stem_frontier (e : E) (c : Cycle) (p : ℝ)
    (h : c.valid .allowed) (a : 0 < p) (b : p < 1)
    (G : Cycle → ℝ) (g : 0 < G c) (s : Continuous G) (T : Set (E × ℝ)) :
    boundary (fun z : E × Cycle × ℝ => z.2.1.valid .allowed ∧ 0 < z.2.2 ∧ z.2.2 < 1)
      (fun z => (z.1,z.2.2 * G z.2.1) ∉ T) (e,c,p) ↔ (e,p * G c) ∈ frontier T := by
  apply context_test (domain:=fun q : Cycle × ℝ => q.1.valid .allowed ∧ 0 < q.2 ∧ q.2 < 1)
    (f:=fun q => q.2 * G q.1) e T ⟨h,a,b⟩ (by fun_prop)
  intro _
  apply covers_of_section
  let r := fun t : ℝ => t/G c
  have eq : r (p * G c) = p := mul_div_cancel_right₀ _ g.ne'
  have z : ContinuousAt r (p * G c) := by unfold r;fun_prop
  have lo := positive_near (show 0 < r (p * G c) by rw [eq];exact a) z
  have hi := z.eventually_lt continuousAt_const (show r (p * G c) < 1 by rw [eq];exact b)
  refine ⟨fun t => (c,r t),?_,continuousAt_const.prodMk z,?_⟩
  · exact Prod.ext rfl eq
  exact (lo.and hi).mono fun t k => ⟨⟨h,k⟩,div_mul_cancel₀ _ g.ne'⟩

end Small

end TriangleRegions
