import EuclideanRepulsion.Model

set_option autoImplicit false

namespace EuclideanRepulsion

theorem pair_symmetrize (x p q w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hw : 0 ≤ w) (hprod : w^2 = p*q)
    (hsmall : pairLoss x p q < x^2/2) :
    2*(w-x)^2 ≤ pairLoss x p q := by
  have hsum : 2*w ≤ p+q := by nlinarith [sq_nonneg (p-q)]
  have hlarge : x < 2*w := by
    by_contra h
    have hx : 2*w ≤ x := le_of_not_gt h
    have hs := sq_nonneg (p+q-x)
    dsimp [pairLoss] at hsmall
    nlinarith
  have hsecond : 0 ≤ p+q+2*w-2*x := by linarith
  have hfactor : 0 ≤ (p+q-2*w)*(p+q+2*w-2*x) :=
    mul_nonneg (by linarith) hsecond
  dsimp [pairLoss]
  nlinarith [hfactor]

theorem uniform_reduction (x y z D : ℝ) (t : Edges) (ht : Legal t)
    (hx : loss x y z D t < x^2/2)
    (hy : loss x y z D t < y^2/2)
    (hz : loss x y z D t < z^2/2) :
    ∃ v w, 0 ≤ v ∧ v ≤ 1 ∧ 0 ≤ w ∧ w ≤ v ∧
      uniformLoss x y z D v w ≤ loss x y z D t := by
  rcases ht with ⟨ha,ha1,hb,hb1,hc,hc1,hd,hd1,he,he1⟩
  let P := t.a*t.b*t.c*t.d
  let v := Real.sqrt P
  let w := t.e*v
  have hab0 : 0 ≤ t.a*t.b := mul_nonneg ha hb
  have hab1 : t.a*t.b ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hb]
  have habc0 : 0 ≤ t.a*t.b*t.c := mul_nonneg hab0 hc
  have habc1 : t.a*t.b*t.c ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab1) hc]
  have hP : 0 ≤ P := mul_nonneg habc0 hd
  have hP1 : P ≤ 1 := by
    dsimp [P]
    nlinarith [mul_nonneg (sub_nonneg.mpr habc1) hd]
  have hv : 0 ≤ v := Real.sqrt_nonneg P
  have hv1 : v ≤ 1 := Real.sqrt_le_one.mpr hP1
  have hv2 : v^2 = P := Real.sq_sqrt hP
  have hw : 0 ≤ w := mul_nonneg he hv
  have hwv : w ≤ v := by dsimp [w]; nlinarith [mul_nonneg (sub_nonneg.mpr he1) hv]
  have hx' : pairLoss x (t.a*t.b) (t.c*t.d) < x^2/2 := by
    dsimp [loss, pairLoss] at *
    nlinarith [sq_nonneg (t.a*t.c*t.e-y), sq_nonneg (t.b*t.d*t.e-y),
      sq_nonneg (t.a*t.d*t.e-z), sq_nonneg (t.b*t.c*t.e-z),
      sq_nonneg (t.a*t.b*t.c*t.d-D)]
  have hy' : pairLoss y (t.a*t.c*t.e) (t.b*t.d*t.e) < y^2/2 := by
    dsimp [loss, pairLoss] at *
    nlinarith [sq_nonneg (t.a*t.b-x), sq_nonneg (t.c*t.d-x),
      sq_nonneg (t.a*t.d*t.e-z), sq_nonneg (t.b*t.c*t.e-z),
      sq_nonneg (t.a*t.b*t.c*t.d-D)]
  have hz' : pairLoss z (t.a*t.d*t.e) (t.b*t.c*t.e) < z^2/2 := by
    dsimp [loss, pairLoss] at *
    nlinarith [sq_nonneg (t.a*t.b-x), sq_nonneg (t.c*t.d-x),
      sq_nonneg (t.a*t.c*t.e-y), sq_nonneg (t.b*t.d*t.e-y),
      sq_nonneg (t.a*t.b*t.c*t.d-D)]
  have hp₁ : v^2 = (t.a*t.b)*(t.c*t.d) := by rw [hv2]; dsimp [P]; ring
  have hp₂ : w^2 = (t.a*t.c*t.e)*(t.b*t.d*t.e) := by
    dsimp [w]
    rw [mul_pow, hv2]
    dsimp [P]
    ring
  have hp₃ : w^2 = (t.a*t.d*t.e)*(t.b*t.c*t.e) := by
    rw [hp₂]
    ring
  have h₁ := pair_symmetrize x (t.a*t.b) (t.c*t.d) v hab0
    (mul_nonneg hc hd) hv hp₁ hx'
  have h₂ := pair_symmetrize y (t.a*t.c*t.e) (t.b*t.d*t.e) w
    (by positivity) (by positivity) hw hp₂ hy'
  have h₃ := pair_symmetrize z (t.a*t.d*t.e) (t.b*t.c*t.e) w
    (by positivity) (by positivity) hw hp₃ hz'
  refine ⟨v,w,hv,hv1,hw,hwv,?_⟩
  dsimp [uniformLoss, loss]
  rw [hv2]
  dsimp [P]
  linarith

theorem uniform_identity (x y z D a b v w : ℝ)
    (hroot : cubic D v = x) (hw : w = (y+z)/2) :
    uniformLoss x y z D a b - uniformLoss x y z D v w =
      (a-v)^2*(a^2+2*a*v+3*v^2+2-2*D) + 4*(b-w)^2 := by
  subst x
  subst w
  dsimp [uniformLoss, cubic]
  ring

theorem uniform_min (x y z D a b v w : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hD : D < 1) (hroot : cubic D v = x) (hw : w = (y+z)/2) :
    uniformLoss x y z D v w ≤ uniformLoss x y z D a b := by
  have hc : 0 ≤ a^2+2*a*v+3*v^2+2-2*D := by
    nlinarith [sq_nonneg a, sq_nonneg v, mul_nonneg ha hv]
  have h := uniform_identity x y z D a b v w hroot hw
  nlinarith [mul_nonneg (sq_nonneg (a-v)) hc, sq_nonneg (b-w)]

theorem uniform_min_eq (x y z D a b v w : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hD : D < 1) (hroot : cubic D v = x) (hw : w = (y+z)/2)
    (heq : uniformLoss x y z D a b = uniformLoss x y z D v w) :
    a = v ∧ b = w := by
  have hc : 0 < a^2+2*a*v+3*v^2+2-2*D := by
    nlinarith [sq_nonneg a, sq_nonneg v, mul_nonneg ha hv]
  have h := uniform_identity x y z D a b v w hroot hw
  have hp : 0 ≤ (a-v)^2*(a^2+2*a*v+3*v^2+2-2*D) :=
    mul_nonneg (sq_nonneg (a-v)) hc.le
  have hb0 : (b-w)^2 = 0 := by nlinarith [sq_nonneg (b-w)]
  have hp0 : (a-v)^2*(a^2+2*a*v+3*v^2+2-2*D) = 0 := by nlinarith
  have ha0 : (a-v)^2 = 0 := (mul_eq_zero.mp hp0).resolve_right (ne_of_gt hc)
  constructor <;> nlinarith [sq_nonneg (a-v), sq_nonneg (b-w)]

theorem switch_identity (x y z D a b : ℝ) :
    uniformLoss y x z D a b - uniformLoss x y z D a b =
      4*(a-b)*(x-y) := by
  dsimp [uniformLoss]
  ring

theorem uniform_strict (x y z D a b v w : ℝ) (ha : 0 ≤ a) (hab : b ≤ a)
    (hv : 0 ≤ v) (hD : D < 1) (hroot : cubic D v = x)
    (hw : w = (y+z)/2) (hresolved : w < v) (hxy : y < x) :
    uniformLoss x y z D v w < uniformLoss y x z D a b := by
  have hmin := uniform_min x y z D a b v w ha hv hD hroot hw
  have hswitch := switch_identity x y z D a b
  have hnonneg : 0 ≤ 4*(a-b)*(x-y) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) (sub_pos.mpr hxy).le
  by_contra h
  have hle : uniformLoss y x z D a b ≤ uniformLoss x y z D v w := le_of_not_gt h
  have heq : uniformLoss x y z D a b = uniformLoss x y z D v w := by linarith
  rcases uniform_min_eq x y z D a b v w ha hv hD hroot hw heq with ⟨rfl,rfl⟩
  have hpos : 0 < 4*(a-b)*(x-y) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hresolved)) (sub_pos.mpr hxy)
  linarith

theorem global_projection (x y z D v w : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hw0 : 0 < w) (hwv : w < v) (hD : D < 1)
    (hroot : cubic D v = x) (hw : w = (y+z)/2)
    (hx : uniformLoss x y z D v w < x^2/2)
    (hy : uniformLoss x y z D v w < y^2/2)
    (hz : uniformLoss x y z D v w < z^2/2) :
    Certified x y z D v w := by
  refine ⟨hv,hv1,hw0,hwv,hroot,hw,?_,?_,?_⟩
  · intro t ht
    by_contra hn
    have hlt : loss x y z D t < uniformLoss x y z D v w := lt_of_not_ge hn
    rcases uniform_reduction x y z D t ht (hlt.trans hx) (hlt.trans hy) (hlt.trans hz)
      with ⟨a,b,ha,ha1,hb,hab,hred⟩
    have hmin := uniform_min x y z D a b v w ha hv.le hD hroot hw
    linarith
  · intro hxy t ht
    by_contra hn
    have hle : loss y x z D t ≤ uniformLoss x y z D v w := le_of_not_gt hn
    rcases uniform_reduction y x z D t ht (hle.trans_lt hy) (hle.trans_lt hx)
        (hle.trans_lt hz) with ⟨a,b,ha,ha1,hb,hab,hred⟩
    have hmin := uniform_strict x y z D a b v w ha hab hv.le hD hroot hw hwv hxy
    linarith
  · intro hxz t ht
    by_contra hn
    have hle : loss z x y D t ≤ uniformLoss x y z D v w := le_of_not_gt hn
    rcases uniform_reduction z x y D t ht (hle.trans_lt hz) (hle.trans_lt hx)
        (hle.trans_lt hy) with ⟨a,b,ha,ha1,hb,hab,hred⟩
    have hw' : w = (z+y)/2 := by rw [hw]; ring
    have hmin := uniform_strict x z y D a b v w ha hab hv.le hD hroot hw' hwv hxz
    have heq : uniformLoss x z y D v w = uniformLoss x y z D v w := by
      dsimp [uniformLoss]; ring
    rw [heq] at hmin
    linarith

end EuclideanRepulsion
