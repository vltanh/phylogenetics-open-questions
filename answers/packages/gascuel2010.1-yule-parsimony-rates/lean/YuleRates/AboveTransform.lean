module
public import YuleRates.AbovePrefactor
public import YuleRates.Growth
@[expose] public noncomputable section
namespace YuleRates
open Filter Set MeasureTheory

def aboveKappa (r : ℝ) := 1-2*delta r
def aboveN (e : ℝ → ℝ) (t : ℝ) := Real.exp t*aboveJ e t*criticalV e t
def aboveForcing (r : ℝ) (x e : ℝ → ℝ) (t : ℝ) := aboveJ e t*(aboveX r x t)^2/2
def aboveF (r : ℝ) (e : ℝ → ℝ) (t : ℝ) := aboveN e t*Real.exp (-aboveKappa r*t)

lemma above_n_derivative (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (aboveN e)
      (Real.exp (aboveKappa r*t)*aboveForcing r x e t) t := by
  have H := (((hasDerivAt_id t).exp).mul (above_j_derivative r x e h t ht)).mul
    (above_v_derivative r x e h t ht)
  have he : Real.exp (aboveKappa r*t)*(Real.exp (delta r*t))^2 = Real.exp t := by
    rw [pow_two,← mul_assoc,← Real.exp_add,← Real.exp_add]
    congr 1
    unfold aboveKappa
    ring
  convert H using 1 <;>
    first
    | rfl
    | simp only [aboveForcing,aboveX,Pi.mul_apply,id_eq]
      rw [mul_pow]
      linear_combination (aboveJ e t*(x t)^2/2)*he

lemma above_n_initial (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e) : aboveN e 0 = 1/3 := by
  simp [aboveN,aboveJ,primitive,criticalV,h.e0]

lemma above_forcing_limit (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e) :
    Tendsto (aboveForcing r x e) atTop (nhds (aboveJinf e*(aboveA e)^2/2)) :=
  (((above_j_limit r hr x e h).2).mul (((above_prefactor r hr x e h).2).pow 2)).div_const 2

lemma above_f_derivative (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (aboveF r e)
      (-aboveKappa r*aboveF r e t+aboveForcing r x e t) t := by
  have H := exp_weight_deriv (aboveN e) _ (-aboveKappa r) 0 t
    (above_n_derivative r x e h t ht)
  have he : Real.exp (aboveKappa r*t)*Real.exp (-aboveKappa r*t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  convert H using 1 <;>
    first
    | funext s; simp only [aboveF,sub_zero]
    | dsimp only [aboveF]
      simp only [sub_zero]
      linear_combination -(aboveForcing r x e t)*he

lemma damped_constant_limit (f b : ℝ → ℝ) (c B : ℝ) (hc : 0 < c)
    (hf : ∀ t ≥ 0, HasDerivAt f (-c*f t+b t) t)
    (hb : Tendsto b atTop (nhds B)) : Tendsto f atTop (nhds (B/c)) := by
  have hd : ∀ t ≥ 0, HasDerivAt (fun s => f s-B/c) (-c*(f t-B/c)+(b t-B)) t := by
    intro t ht
    convert (hf t ht).sub_const (B/c) using 1 <;>
      first | rfl | (field_simp [hc.ne']; ring)
  have H := damped_converges_zero (fun _ => c) (fun t => b t-B) (fun t => f t-B/c) c hc hd
    (fun _ _ => le_rfl) (by simpa using hb.sub_const B)
  convert H.add_const (B/c) using 1 <;> simp

end YuleRates
