module

public import TriangleRegions.RatioOpen

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical
open Filter Set Topology

namespace Ratio

variable {v : Ratio} {r t ε : ℝ}

/-- At a simultaneous upper edge, tilt the shifts around half the odds. -/
def tilt (v : Ratio) (r ε : ℝ) : Ratio :=
  (v.a*(1-(1+r/2)*ε),v.b+v.a*ε*(r/2)*v.A (r/2),v.u)

def slope (v : Ratio) (r t : ℝ) := 1+v.u*(t+r/2+(r/2)*t)

theorem tilt_D (v : Ratio) (r ε t : ℝ) :
    (v.tilt r ε).D t = v.D t-v.a*ε*(t-r/2)*v.slope r t := by
  simp only [tilt,D,A,slope,a,b,u]
  ring

theorem tilt_lower (s : v.regular r) (a : 0 < v.a) (b : 0 < v.b)
    (e : 0 < ε) (p : 0 < t) :
    (1-(1+r/2)*ε)*v.D t < (v.tilt r ε).D t := by
  have o := s.2.1
  have h := s.1.A_pos (half_pos o)
  rw [← sub_pos,show (v.tilt r ε).D t-(1-(1+r/2)*ε)*v.D t =
      ε*(v.a*(r/2)*v.A (r/2)+(1+r/2)*v.b)*(1+t) by
    simp only [tilt,D,A,Ratio.a,Ratio.b,u]
    ring]
  positivity

theorem tilt_N (s : v.regular r) (a : 0 < v.a) (e : 0 < ε) (p : 0 < t)
    (le : t ≤ r/2) : (v.tilt r ε).N₁ t < v.N₁ t := by
  have o := s.2.1
  have z := s.1.A_pos p
  have h := s.1.A_pos (half_pos o)
  have f := s.1.F_pos p
  have i := s.1.1
  have d : v.D t ≤ (v.tilt r ε).D t := by
    rw [tilt_D]
    have g : 0 < v.slope r t := by unfold slope; positivity
    linarith [mul_nonneg (mul_nonneg (mul_pos a e).le (sub_nonneg.mpr le)) g.le]
  have y : v.b < (v.tilt r ε).b := lt_add_of_pos_right _ (by positivity)
  unfold N₁
  change v.F t*(v.u*t-(v.tilt r ε).b)-v.A t*(v.tilt r ε).D t < _
  linarith [mul_lt_mul_of_pos_left y f,mul_le_mul_of_nonneg_left d z.le]

theorem tilt_gap (s : v.regular r) (a : 0 < v.a) (e : 0 < ε)
    (p : 0 < t) (h : (v.tilt r ε).feasible t .allowed)
    (aT : v.a*v.T r = v.u) (bT : v.b*v.T r = v.u^2*r^2) :
    t < r/2 ∨ 2*r < t := by
  have u := s.1.1
  have o := s.2.1
  have T : 0 < v.T r := by unfold Ratio.T; positivity
  have m : 0 < v.slope r t := by unfold slope; positivity
  obtain ⟨l,k⟩ := upper_factor aT bT t
  rcases lt_or_ge t (r/2) with j|j
  · exact .inl j
  right
  have z : 0 < v.E₂ t := by
    have q := Mode.upper_nonneg h.2.2.2.2
    have d : (v.tilt r ε).D t ≤ v.D t := by
      rw [tilt_D]
      exact sub_le_self _ (by have := sub_nonneg.mpr j; positivity)
    have g : (v.tilt r ε).a < v.a :=
      mul_lt_of_lt_one_right a (sub_lt_self _ (by positivity))
    apply q.trans_lt
    unfold E₂
    change (v.tilt r ε).D t+(v.tilt r ε).a*v.u*t^2-v.u*t < _
    linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right g u) (sq_pos_of_pos p)]
  have tr : r < t := by
    by_contra! low
    have bad := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v.u) (sub_nonpos.mpr low))
      (show 0 ≤ 2*t-r by linarith)
    exact (mul_pos z T).not_ge (k.trans_le bad)
  have w : v.A (r/2) < v.slope r t := by
    unfold A slope
    linarith [mul_pos u p,mul_pos (mul_pos u o) p]
  have g : (r/2)*v.A (r/2) < (t-r/2)*v.slope r t :=
    (mul_lt_mul_of_pos_left w (half_pos o)).trans
      (mul_lt_mul_of_pos_right (by linarith) m)
  have y : 0 < v.E₁ t := by
    have q := Mode.upper_nonneg h.2.2.1
    apply q.trans_lt
    unfold E₁
    rw [tilt_D]
    change _+(v.b+v.a*ε*(r/2)*v.A (r/2))-v.u*t < _
    linarith [mul_lt_mul_of_pos_left g (mul_pos a e)]
  by_contra! low
  have bad := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg v.u) (sub_nonneg.mpr tr.le)) (sub_nonpos.mpr low)
  exact (mul_pos y T).not_ge (l.trans_le bad)

theorem before_half (s : v.regular r) (a : v.a*v.T r = v.u)
    (b : v.b*v.T r = v.u^2*r^2) (p : 0 < t) (k : t < r/2)
    (h : 0 < v.N₁ t) : v.feasible t .strict := by
  have o := s.2.1
  have u := s.1.1
  have T : 0 < v.T r := by unfold Ratio.T; positivity
  obtain ⟨i,j⟩ := upper_factor a b t
  refine ⟨s.spread a b p,h,?_,?_,?_⟩
  · apply pos_of_mul_pos_left (b:=v.T r) _ T.le
    rw [i]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by linarith)
  · apply pos_of_mul_pos_left (b:=v.T r) _ T.le
    have id : v.N₂ t*v.T r = 1+r^2*v.u*(1-v.u)+3*r*v.u+
        t*v.u^2*((3*r-2*t)*t+(6*r-3*t)) := by
      unfold N₂ D F A Ratio.T
      unfold Ratio.T at a b
      linear_combination -t*((1+2*v.u*t+v.u*t^2)+(1+t)*(1+v.u*t))*a-(1+t)^2*b
    rw [id]
    have j₁ : 0 < 3*r-2*t := by linarith
    have j₂ : 0 < 6*r-3*t := by linarith
    have j₃ := sub_pos.mpr s.1.2
    positivity
  apply pos_of_mul_pos_left (b:=v.T r) _ T.le
  rw [j]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by linarith)

end Ratio

end TriangleRegions
