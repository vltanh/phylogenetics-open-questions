module

public import TriangleRegions.Context
public import TriangleRegions.Rectangle
public import TriangleRegions.StemFrontier

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical
open Filter Set Topology

namespace Small

variable {p : Input} {c : Cycle}

/-- Realization near one valid preimage by dividing by its positive gains. -/
theorem Input.gain_section {R X Y : Cycle → ℝ} {f : Input → Point}
    (h : p.valid) (e : ∀ q, f q = (R q.c,q.a*X q.c,q.b*Y q.c))
    (x : 0 < X p.c) (y : 0 < Y p.c) (cx : Continuous X) (cy : Continuous Y)
    (j : ∃ g : ℝ → Cycle, g (R p.c) = p.c ∧ ContinuousAt g (R p.c) ∧
      ∀ᶠ t in 𝓝 (R p.c), (g t).valid .allowed ∧ R (g t) = t) :
    ∃ g : Point → Input, g (f p) = p ∧ ContinuousAt g (f p) ∧
      ∀ᶠ d in 𝓝 (f p), (g d).valid ∧ f (g d) = d := by
  obtain ⟨g,r,c,b⟩ := j
  let a : Point → Cycle := fun d => g d.ρ
  have u : a (f p) = p.c := by rw [e];exact r
  have v : ContinuousAt a (f p) := by rw [e];exact c.comp_of_eq continuousAt_fst rfl
  have good : ∀ᶠ d in 𝓝 (f p), (a d).valid .allowed ∧ R (a d) = d.ρ := by
    rw [e]
    exact (show ContinuousAt Point.ρ (R p.c,p.a*X p.c,p.b*Y p.c) from continuousAt_fst).eventually b
  let s : Point → Input := fun d => (a d,d.A/X (a d),d.B/Y (a d))
  have t : s (f p) = p := by
    unfold s
    rw [u,e]
    change (p.c,p.a*X p.c/X p.c,p.b*Y p.c/Y p.c) = p
    rw [mul_div_cancel_right₀ _ x.ne',mul_div_cancel_right₀ _ y.ne']
    rfl
  have m := cx.continuousAt.comp v
  have n := cy.continuousAt.comp v
  have e₁ : X (a (f p)) ≠ 0 := by rw [u]; exact x.ne'
  have e₂ : Y (a (f p)) ≠ 0 := by rw [u]; exact y.ne'
  have w : ContinuousAt s (f p) := v.prodMk
    (((show ContinuousAt Point.A (f p) by unfold Point.A;fun_prop).div m e₁).prodMk
      ((show ContinuousAt Point.B (f p) by unfold Point.B;fun_prop).div n e₂))
  refine ⟨s,t,w,?_⟩
  have stems : ∀ᶠ q in 𝓝 p, 0 < q.a ∧ q.a < 1 ∧ 0 < q.b ∧ q.b < 1 := by
    simp only [eventually_and]
    have ca : ContinuousAt Input.a p := by unfold Input.a;fun_prop
    have cb : ContinuousAt Input.b p := by unfold Input.b;fun_prop
    exact ⟨positive_near h.2.1 ca,ca.eventually_lt continuousAt_const h.2.2.1,
      positive_near h.2.2.2.1 cb,cb.eventually_lt continuousAt_const h.2.2.2.2⟩
  have along : Tendsto s (𝓝 (f p)) (𝓝 p) := by simpa only [t] using w.tendsto
  filter_upwards [along.eventually stems,good,m.eventually_ne e₁,n.eventually_ne e₂] with d v k i j
  refine ⟨⟨k.1,v⟩,?_⟩
  rw [e]
  change (R (a d),d.A/X (a d)*X (a d),d.B/Y (a d)*Y (a d)) = d
  change X (a d) ≠ 0 at i
  change Y (a d) ≠ 0 at j
  rw [k.2,div_mul_cancel₀ _ i,div_mul_cancel₀ _ j]
  rfl

theorem fixed_P (h : c.valid .allowed) :
    ∃ g : ℝ → Cycle, g (c.x/(c.P*c.Q)) = c ∧ ContinuousAt g (c.x/(c.P*c.Q)) ∧
      ∀ᶠ t in 𝓝 (c.x/(c.P*c.Q)), (g t).valid .allowed ∧
        (g t).x/((g t).P*(g t).Q) = t := by
  let ρ := c.x/(c.P*c.Q)
  let Q := fun t => (1-c.P)/(1-t*c.P)
  let C : ℝ → Cycle := fun t => ((1-Q t)/(2-c.P-Q t),c.P+Q t-1,c.h,c.k)
  have l := h.1.P_pos
  have r := h.1.Q_pos
  have one := h.1.P_lt
  have two := h.1.Q_lt
  have e : c.P+c.Q-1 = c.x := by unfold Cycle.P Cycle.Q; ring
  have b : 1-ρ*c.P ≠ 0 := by
    have m : ρ < 1 := (div_lt_one (mul_pos l r)).mpr h.1.gap
    exact ne_of_gt (by nlinarith)
  have z : Q ρ = c.Q := by
    apply (div_eq_iff b).mpr
    unfold ρ
    field_simp
    linarith
  have i : C ρ = c := by
    unfold C
    rw [z,e]
    have f : (1-c.Q)/(2-c.P-c.Q) = c.g := by
      apply (div_eq_iff (by linarith : 2-c.P-c.Q ≠ 0)).mpr
      unfold Cycle.P Cycle.Q
      ring
    rw [f]
    rfl
  have q : ContinuousAt Q ρ := by unfold Q;fun_prop (disch := exact b)
  have u : ContinuousAt C ρ := by
    unfold C
    fun_prop (disch := rw [z];linarith)
  have proper : ∀ᶠ d in 𝓝 c, d.proper := by
    obtain ⟨j,k,l,m⟩ := h.1
    have g : ContinuousAt Cycle.g c := by unfold Cycle.g; fun_prop
    have x : ContinuousAt Cycle.x c := by unfold Cycle.x; fun_prop
    simp only [Cycle.proper,eventually_and]
    exact ⟨positive_near j g,g.eventually_lt continuousAt_const k,positive_near l x,
      x.eventually_lt continuousAt_const m⟩
  have atc : Tendsto C (𝓝 ρ) (𝓝 c) := by simpa only [i] using u.tendsto
  refine ⟨C,i,u,?_⟩
  filter_upwards [atc.eventually proper,q.eventually_lt continuousAt_const
    (by rw [z];exact two : Q ρ < 1),
    (show ContinuousAt (fun t => 1-t*c.P) ρ by fun_prop).eventually_ne b] with t k m n
  have d : 2-c.P-Q t ≠ 0 := by linarith
  have p : (C t).P = c.P := by
    change (1-Q t)/(2-c.P-Q t)+(1-(1-Q t)/(2-c.P-Q t))*(c.P+Q t-1) = c.P
    field_simp
    ring
  have f : (C t).Q = Q t := by
    change 1-(1-Q t)/(2-c.P-Q t)+(1-Q t)/(2-c.P-Q t)*(c.P+Q t-1) = Q t
    field_simp
    ring
  refine ⟨⟨k,h.2⟩,(div_eq_iff (mul_pos k.P_pos k.Q_pos).ne').mpr ?_⟩
  rw [p,f]
  change c.P+Q t-1 = t*(c.P*Q t)
  have w : Q t*(1-t*c.P) = 1-c.P := div_mul_cancel₀ _ n
  linarith

theorem Input.valid.sectionS (h : p.valid) :
    ∃ g : Point → Input, g p.aboveS = p ∧ ContinuousAt g p.aboveS ∧
      ∀ᶠ d in 𝓝 p.aboveS, (g d).valid ∧ (g d).aboveS = d :=
  gain_section (R:=fun c => c.x/(c.P*c.Q)) (X:=Cycle.P) (Y:=Cycle.Q) h (fun _ => rfl)
    h.1.1.P_pos h.1.1.Q_pos (by unfold Cycle.P Cycle.g Cycle.x;fun_prop)
    (by unfold Cycle.Q Cycle.g Cycle.x;fun_prop) (fixed_P h.1)

end Small

end TriangleRegions
