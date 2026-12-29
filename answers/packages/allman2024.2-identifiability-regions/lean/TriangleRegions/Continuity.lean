module

public import TriangleRegions.Chart

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

variable {v : Ratio} {r : ℝ} {d : Values} {m : Mode}

theorem positive_near {X : Type} [TopologicalSpace X] {x : X} {f : X → ℝ}
    (h : 0 < f x) (c : ContinuousAt f x) : ∀ᶠ t in 𝓝 x, 0 < f t :=
  continuousAt_const.eventually_lt c h

theorem Params.observe_continuous : Continuous Params.observe := by
  unfold Params.observe Params.x Params.y Params.z Params.cycle
    Cycle.M Cycle.N Cycle.K Cycle.P Cycle.Q Cycle.U Cycle.V Cycle.mix Cycle.x
    Cycle.g Cycle.h Cycle.k
  fun_prop

theorem Values.swapY_continuous : Continuous Values.swapY := by
  unfold Values.swapY Values.y Values.x Values.z Values.xy Values.xz Values.yz
  fun_prop

theorem Values.swapZ_continuous : Continuous Values.swapZ := by
  unfold Values.swapZ Values.y Values.x Values.z Values.xy Values.xz Values.yz
  fun_prop

theorem Values.pos.near (h : d.pos) : ∀ᶠ e in 𝓝 d, e.pos := by
  unfold Values.pos Values.y Values.x Values.z Values.xy Values.xz Values.yz at *
  simp only [eventually_and]
  exact ⟨positive_near h.1 (by fun_prop),positive_near h.2.1 (by fun_prop),
    positive_near h.2.2.1 (by fun_prop),positive_near h.2.2.2.1 (by fun_prop),
    positive_near h.2.2.2.2.1 (by fun_prop),positive_near h.2.2.2.2.2 (by fun_prop)⟩

theorem Values.pos.cont (h : d.pos) : ContinuousAt Values.ratios d := by
  have x := h.1
  have y := h.2.1
  have z := h.2.2.1
  unfold Values.ratios Values.y Values.x Values.z Values.xy Values.xz Values.yz at *
  fun_prop (disch := positivity)

theorem Ratio.regular.cont (s : v.regular r) :
    ContinuousAt (fun t : Ratio × ℝ => t.1.cycle t.2) (v,r) := by
  have h := s.1.1
  have r₀ := s.2.1
  have d₀ := s.2.2
  have a := s.1.A_pos r₀
  have f := s.1.F_pos r₀
  unfold Ratio.cycle Ratio.N₁ Ratio.N₂ Ratio.D Ratio.F Ratio.A Ratio.a Ratio.b Ratio.u at *
  fun_prop (disch := first | exact d₀.ne' | exact f.ne' | positivity)

theorem Values.feasible.cont (s : d.feasible r m) :
    ContinuousAt (fun t : Values × ℝ => t.1.lift t.2) (d,r) := by
  have reg := s.2.1.1
  have h : ContinuousAt (fun t : Values × ℝ => t.1.ratios) (d,r) :=
    s.1.cont.comp_of_eq (x:=(d,r)) continuousAt_fst rfl
  have c : ContinuousAt (fun t : Values × ℝ => t.1.ratios.cycle t.2) (d,r) :=
    reg.cont.comp_of_eq (x:=(d,r)) (h.prodMk continuousAt_snd) rfl
  have u := reg.1.1
  have r₀ := reg.2.1
  unfold Values.lift
  apply c.prodMk
  unfold Ratio.D Ratio.A Ratio.a Ratio.b Ratio.u Values.x Values.y Values.z at *
  fun_prop (disch := positivity)

theorem Ratio.feasible.near (s : v.feasible r .strict) :
    ∀ᶠ w in 𝓝 v, w.feasible r .strict := by
  simp only [Ratio.feasible,Ratio.regular,Ratio.valid,Mode.lower,Mode.upper,
    show Mode.strict ≠ Mode.closed by decide,↓reduceIte,eventually_and] at s ⊢
  refine ⟨⟨⟨positive_near s.1.1.1 ?_,?_⟩,Eventually.of_forall (fun _ => s.1.2.1),
      positive_near s.1.2.2 ?_⟩,positive_near s.2.1 ?_,positive_near s.2.2.1 ?_,
    positive_near s.2.2.2.1 ?_,positive_near s.2.2.2.2 ?_⟩
  · unfold Ratio.u; fun_prop
  · exact (show ContinuousAt Ratio.u v by unfold Ratio.u; fun_prop).eventually_lt
      continuousAt_const s.1.1.2
  all_goals
    simp only [Ratio.N₁,Ratio.N₂,Ratio.E₁,Ratio.E₂,Ratio.D,Ratio.F,Ratio.A,
      Ratio.a,Ratio.b,Ratio.u]
    fun_prop

theorem Values.feasible.near (s : d.feasible r .strict) :
    ∀ᶠ e in 𝓝 d, e.feasible r .strict := by
  have h := s.1.cont
  simp only [Values.feasible,Mode.lower,show Mode.strict ≠ Mode.closed by decide,↓reduceIte,
    eventually_and] at s ⊢
  refine ⟨s.1.near,h.eventually s.2.1.near,positive_near s.2.2.1 ?_,
    positive_near s.2.2.2.1 ?_,positive_near s.2.2.2.2 ?_⟩
  all_goals
    simp only [Values.J,Values.Y,Values.Z,Values.x,Values.y,Values.z,Ratio.D,Ratio.A,
      Ratio.a,Ratio.b,Ratio.u]
    fun_prop

end TriangleRegions
