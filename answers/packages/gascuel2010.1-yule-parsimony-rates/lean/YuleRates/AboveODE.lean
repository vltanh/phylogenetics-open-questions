module
public import YuleRates.CriticalODE
public import YuleRates.Tails
@[expose] public noncomputable section
namespace YuleRates
open Filter Set MeasureTheory

lemma above_parameters (r : ℝ) (hr : 1/6 < r) : 0 < delta r := by
  unfold delta
  linarith

lemma above_v_bounds (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (t : ℝ) (ht : 0 ≤ t) : 0 < criticalV e t ∧ criticalV e t ≤ 1/3 := by
  have hl := tie_lt_third r x e h t ht
  have he := (h.probabilities t ht).1
  unfold criticalV
  constructor <;> linarith

lemma above_x_derivative (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivAt x (-(delta r+criticalV e t)*x t) t := by
  convert h.dx t ht using 1
  unfold biasFlow delta criticalV
  ring

lemma above_v_derivative (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (criticalV e)
      (-(1+3*criticalV e t/2)*criticalV e t+(x t)^2/2) t := by
  convert (h.de t ht).const_sub (1/3) using 1 <;>
    first | rfl | (unfold criticalV tieFlow; ring)

lemma above_x_bound (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (t : ℝ) (ht : 0 ≤ t) : 0 < x t ∧ x t ≤ Real.exp (-delta r*t) := by
  have H := homogeneous_bound (fun s => delta r+criticalV e s) x (delta r) 0 t
    (above_parameters r hr) ht (above_x_derivative r x e h)
    (fun s hs => le_add_of_nonneg_right (above_v_bounds r x e h s hs).1.le)
  have hp := bias_positive r x e h t ht
  rw [abs_of_pos hp,h.x0] at H
  simpa using And.intro hp H

lemma above_v_exponential (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ t ≥ 0, |criticalV e t| ≤ M*Real.exp (-a*t) := by
  have hb : ∀ t ≥ 0, |(x t)^2/2| ≤ (1/2)*Real.exp (-(2*delta r)*(t-0)) := by
    intro t ht
    have H := above_x_bound r hr x e h t ht
    have he : (Real.exp (-delta r*t))^2 = Real.exp (-(2*delta r)*t) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [abs_of_nonneg (by positivity : 0 ≤ (x t)^2/2),sub_zero]
    have hsq : (x t)^2 ≤ (Real.exp (-delta r*t))^2 := by nlinarith
    rw [he] at hsq
    linarith
  obtain ⟨M,a,hM,ha,hB⟩ := exponential_forcing_bound
    (fun t => 1+3*criticalV e t/2) (fun t => (x t)^2/2) (criticalV e)
    1 (2*delta r) (1/2) 0 (by norm_num) (by have := above_parameters r hr; positivity)
    (by norm_num) (above_v_derivative r x e h)
    (fun t ht => by have := above_v_bounds r x e h t ht; linarith) hb
  refine ⟨M,a,hM,ha,?_⟩
  simpa only [sub_zero] using hB

lemma above_v_integrable (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e) :
    IntegrableOn (criticalV e) (Ioi 0) := by
  obtain ⟨M,a,hM,ha,hB⟩ := above_v_exponential r hr x e h
  apply integrable_exp_bound (criticalV e) 0 a M ha
  · exact fun t ht => (above_v_derivative r x e h t ht.out.le).continuousAt.continuousWithinAt
  · simpa only [sub_zero] using fun t (ht : 0 < t) => hB t ht.le

end YuleRates
