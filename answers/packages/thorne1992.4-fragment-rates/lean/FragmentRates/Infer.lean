module
public import FragmentRates.Obs
@[expose] public noncomputable section
namespace FragmentRates
open Polynomial Finset

theorem log_bounds (x y : ℝ) (xy : x < y) (yl : y < 1) :
    1/(1-x) ≤ secant x y ∧ secant x y ≤ 1/(1-y) := by
  have b := sub_pos.mpr yl
  have a := sub_pos.mpr (xy.trans yl)
  have c := sub_pos.mpr xy
  have u := Real.log_le_sub_one_of_pos (div_pos a b)
  have v := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div a.ne' b.ne'] at u
  rw [Real.log_div b.ne' a.ne'] at v
  unfold secant
  constructor
  · rw [div_le_div_iff₀ a c]
    field_simp at v
    linarith
  rw [div_le_div_iff₀ c b]
  field_simp at u
  linarith

theorem telescope (x y z : ℝ) (xy : x < y) (yz : y < z) (zl : z < 1) :
    secant x y ≤ secant x z ∧ secant x z ≤ secant y z := by
  have v := (log_bounds x y xy (yz.trans zl)).2.trans (log_bounds y z yz zl).1
  have h (a b : ℝ) (e : a < b) :
      secant a b * (b-a) = Real.log (1-a) - Real.log (1-b) := by
    exact div_mul_cancel₀ _ (sub_pos.mpr e).ne'
  have t := sub_pos.mpr (xy.trans yz)
  constructor
  · apply le_of_mul_le_mul_right _ t
    linarith [h x z (xy.trans yz),h x y xy,h y z yz,
      mul_le_mul_of_nonneg_right v (sub_nonneg.mpr yz.le)]
  apply le_of_mul_le_mul_right _ t
  linarith [h x z (xy.trans yz),h x y xy,h y z yz,
    mul_le_mul_of_nonneg_right v (sub_nonneg.mpr xy.le)]

theorem death_order (k a j b : ℝ) (hk : 0 < k) (ka : k < a) (jb : j < b)
    (bl : b < 1) (kj : k < j) (ab : a < b) :
    survives j b ≤ survives k a := by
  have h := (telescope k a b ka ab bl).1.trans (telescope k j b kj jb bl).2
  have w := (log_bounds k a ka (ab.trans bl)).1
  have u : 0 < 1-k := by linarith
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul ab.le h
    ((div_pos one_pos u).le.trans w) (by linarith)))

theorem leading_order (r k a t j b : ℝ) (m : ℕ)
    (hr : 0 ≤ r) (rt : r < t) (ht : t < 1)
    (hk : 0 < k) (ka : k < a) (al : a < 1) (hj : 0 < j) (jb : j < b) (bl : b < 1)
    (pole_eq : theta r k = theta t j) (empty : (1-k)*a^m = (1-j)*b^m) :
    leading r k a m < leading t j b m := by
  have jk : j < k := by
    unfold theta at pole_eq
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr rt) (sub_pos.mpr (jb.trans bl)),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (rt.trans ht).le)]
  have ba : b < a := by
    by_contra! h
    have p := pow_le_pow_left₀ (hk.trans ka).le h m
    have f : 0 < a^m := pow_pos (hk.trans ka) _
    have e := mul_lt_mul_of_pos_right (show 1-k < 1-j by linarith) f
    exact (ne_of_lt (e.trans_le (mul_le_mul_of_nonneg_left p (by linarith)))) empty
  have g : (1-k)*r < (1-j)*t := by unfold theta at pole_eq; linarith
  have nn : 0 ≤ (1-k)*r := mul_nonneg (by linarith) hr
  have s := death_order j b k a hj jb ka al jk ba
  have p := pow_lt_pow_left₀ g nn (Nat.succ_ne_zero m)
  have f : 0 < survives k a := Real.exp_pos _
  exact (mul_lt_mul_of_pos_right p (pow_pos f m)).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f.le s m) (pow_nonneg (nn.trans g.le) _))

theorem multiplicity (P Q B : Poly) (z : ℝ) (p : P.eval z ≠ 0)
    (nb : B ≠ 0) (root : B.eval z = 0) (i j : ℕ)
    (h : P * B^i = Q * B^j) : j ≤ i := by
  by_contra! lt
  have t := Nat.sub_pos_of_lt lt
  have e : P * B^i = Q * B^(j-i) * B^i := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel lt.le, h]
  have a := mul_right_cancel₀ (pow_ne_zero i nb) e
  have v := congrArg (Polynomial.eval z) a
  simp [root,zero_pow t.ne'] at v
  exact p v

theorem unique_pole (x y : ℝ) (i j : ℕ) (P Q : Poly) (hx : 0 < x) (hi : 0 < i)
    (p : P.eval x⁻¹ ≠ 0) (q : Q.eval y⁻¹ ≠ 0)
    (h : P * linear y^j = Q * linear x^i) : x = y ∧ i = j ∧ P = Q := by
  have z : (linear x).eval x⁻¹ = 0 := by simp [linear,hx.ne']
  have e : x = y := by
    by_contra a
    have g : (linear y).eval x⁻¹ ≠ 0 := by
      simp only [linear,eval_sub,eval_one,eval_mul,eval_C,eval_X,ne_eq,sub_eq_zero]
      rw [← div_eq_mul_inv,eq_comm,div_eq_iff hx.ne',one_mul]
      exact Ne.symm a
    have v := congrArg (Polynomial.eval x⁻¹) h
    rw [eval_mul,eval_mul,eval_pow,eval_pow,z,zero_pow hi.ne',mul_zero] at v
    exact mul_ne_zero p (pow_ne_zero _ g) v
  subst y
  have nb : linear x ≠ 0 := by
    intro t
    have a := congrArg (Polynomial.eval (0:ℝ)) t
    simp [linear] at a
  have eq := le_antisymm (multiplicity P Q _ _ p nb z j i h)
    (multiplicity Q P _ _ q nb z i j h.symm)
  subst j
  exact ⟨rfl,rfl,mul_right_cancel₀ (pow_ne_zero i nb) h⟩

theorem background (x p : ℝ) (e : ℕ) (P T R : Poly) (hx : 0 < x) (he : 0 < e)
    (hp : P.eval x⁻¹ ≠ 0)
    (h : T = C (p * e * x) * P + linear x * R) :
    T.eval x⁻¹ / (e * x * P.eval x⁻¹) = p := by
  have f : (e:ℝ) ≠ 0 := by positivity
  rw [h, div_eq_iff (mul_ne_zero (mul_ne_zero f hx.ne') hp)]
  simp [linear,hx.ne']
  ring

end FragmentRates
