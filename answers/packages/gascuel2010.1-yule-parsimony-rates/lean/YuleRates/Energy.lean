module
public import YuleRates.Parameters
public import YuleRates.FirstContact
public import YuleRates.Bounds
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

def yShift (r : ℝ) (x : ℝ → ℝ) (t : ℝ) := x t-base r
def zShift (r : ℝ) (e : ℝ → ℝ) (t : ℝ) := 2*r-e t

def yField (r y z : ℝ) := -z*(base r+y)
def zField (r y z : ℝ) := base r*y-damping r*z+y^2/2-3*z^2/2

lemma shifted_derivatives (r : ℝ) (hr : 0 < r) (hc : r < 1/6)
    (x e : ℝ → ℝ) (h : Trajectory r x e) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (yShift r x) (yField r (yShift r x t) (zShift r e t)) t ∧
    HasDerivAt (zShift r e) (zField r (yShift r x t) (zShift r e t)) t := by
  have hp := base_parameters r hr hc
  constructor
  · convert (h.dx t ht).sub_const (base r) using 1 <;> first | rfl | (dsimp only [yShift,zShift,yField,biasFlow]; ring)
  · convert (h.de t ht).const_sub (2*r) using 1 <;> first | rfl | (dsimp only [yShift,zShift,zField,tieFlow,damping]; nlinarith [hp.2.1])

lemma shifted_energy_positive (r : ℝ) (hr : 0 < r) (hc : r < 1/6)
    (x e : ℝ → ℝ) (h : Trajectory r x e) (u : ℝ) (hu : 0 ≤ u) :
    0 < (yShift r x u)^2+(zShift r e u)^2 := by
  let V : ℝ → ℝ := fun t => (yShift r x t)^2+(zShift r e t)^2
  let F : ℝ → ℝ := fun t => V t*Real.exp (5*t)
  have hV (t : ℝ) (ht : 0 ≤ t) : HasDerivAt V
      (-zShift r e t*(yShift r x t)^2-(2*damping r+3*zShift r e t)*(zShift r e t)^2) t := by
    obtain ⟨hy,hz⟩ := shifted_derivatives r hr hc x e h t ht
    convert (hy.pow 2).add (hz.pow 2) using 1 <;> simp only [yField,zField] <;> ring
  have hF (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F
      (((5-zShift r e t)*(yShift r x t)^2+
        (5-2*damping r-3*zShift r e t)*(zShift r e t)^2)*Real.exp (5*t)) t := by
    have h5 : HasDerivAt (fun s : ℝ => 5*s) 5 t := by
      convert (hasDerivAt_id t).const_smul (5:ℝ) using 1 <;> first | rfl | simp [smul_eq_mul]
    convert (hV t ht).mul h5.exp using 1 <;> dsimp only [F,V] <;> ring
  have hcoeff (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ 5-zShift r e t ∧ 0 ≤ 5-2*damping r-3*zShift r e t := by
    have he := (h.probabilities t ht).1
    simp only [zShift,damping]
    constructor <;> linarith
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hF t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hF t ht.le).deriv]
      obtain ⟨ha,hb⟩ := hcoeff t ht.le
      exact mul_nonneg (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))) (Real.exp_pos _).le
  have h0 : 0 < F 0 := by
    dsimp only [F,V,yShift,zShift]
    rw [h.x0,h.e0]
    simp only [mul_zero,Real.exp_zero,mul_one,sub_zero]
    nlinarith [sq_pos_of_pos (show 0 < 2*r by linarith),sq_nonneg (1-base r)]
  have hprod : 0 < V u*Real.exp (5*u) := h0.trans_le (hm (by simp) hu hu)
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 hprod

end YuleRates
