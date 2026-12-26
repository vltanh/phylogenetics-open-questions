module

public import SplitRecall.Divergence

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


private noncomputable def twice (x : ℝ) :=
  (1+x) * log (1+x) + (1-x) * log (1-x)

private noncomputable def slope (x : ℝ) := log (1+x) - log (1-x)

private theorem twice_cont : Continuous twice :=
  (continuous_mul_log.comp (continuous_const.add continuous_id')).add
    (continuous_mul_log.comp (continuous_const.sub continuous_id'))

private theorem twice_deriv {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    HasDerivAt twice (slope x) x := by
  have u := (hasDerivAt_mul_log (x := 1+x) (by linarith)).comp x
    ((hasDerivAt_id' x).const_add 1)
  have v := (hasDerivAt_mul_log (x := 1-x) (by linarith)).comp x
    ((hasDerivAt_id' x).const_sub 1)
  convert u.add v using 1
  · rfl
  unfold slope; ring

private theorem slope_deriv {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    HasDerivAt slope (2/(1-x^2)) x := by
  have a : 0 < 1+x := by linarith
  have b : 0 < 1-x := by linarith
  have u := ((hasDerivAt_id' x).const_add 1).log a.ne'
  have v := ((hasDerivAt_id' x).const_sub 1).log b.ne'
  convert u.sub v using 1
  · rfl
  have g : 0 < 1-x^2 := by nlinarith
  field_simp
  ring

private theorem slope_bound {t x : ℝ} (ht : 0 < t) (h : t < 1)
    (hx : 0 ≤ x) (k : x < 1) : 0 ≤ t * slope x - slope (t*x) - (2*t*(1-t^2)/3)*x^3 := by
  let f (x : ℝ) := t * slope x - slope (t*x) - (2*t*(1-t^2)/3)*x^3
  let g (x : ℝ) := t * (2/(1-x^2)) - 2/(1-(t*x)^2) * t - 2*t*(1-t^2)*x^2
  have d (y : ℝ) (hy : y ∈ Set.Icc 0 x) : HasDerivAt f (g y) y := by
    have ly := hy.2.trans_lt k
    have l : t*y < 1 := by nlinarith [hy.1]
    have a := ((slope_deriv hy.1 ly).const_mul t).sub
      ((slope_deriv (mul_nonneg ht.le hy.1) l).comp y ((hasDerivAt_id' y).const_mul t)
        |>.congr_deriv (show 2 / (1 - (t * y) ^ 2) * (t * 1) = 2 / (1 - (t * y) ^ 2) * t by ring))
    convert a.sub (((hasDerivAt_id' y).pow 3).const_mul (2*t*(1-t^2)/3)) using 1
    · rfl
    unfold g; ring
  have m : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    rw [interior_Icc] at hy
    have u := hy.2.trans k
    have a : 0 < 1-y^2 := by nlinarith [hy.1]
    have b : 0 < 1-(t*y)^2 := by
      have z := mul_le_of_le_one_left hy.1.le h.le
      have l := mul_nonneg ht.le hy.1.le
      nlinarith
    have v : (1-y^2) * (1-(t*y)^2) ≤ 1 :=
      (mul_le_of_le_one_left b.le (by nlinarith : 1-y^2 ≤ 1)).trans (by nlinarith)
    have tv := mul_le_mul_of_nonneg_left v
      (show 0 ≤ 2*t*(1-t^2)*y^2 by
        have e : 0 ≤ 1-t^2 := by nlinarith
        positivity)
    unfold g
    rw [mul_pow] at b
    field_simp
    linarith only [tv]
  have k := m (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simpa [f,slope] using k

private theorem twice_bound {t x : ℝ} (ht : 0 < t) (h : t < 1)
    (hx : 0 ≤ x) (k : x ≤ 1) : twice (t*x) ≤ t^2 * twice x - (t^2*(1-t^2)/6)*x^4 := by
  let f (x : ℝ) := t^2 * twice x - twice (t*x) - (t^2*(1-t^2)/6)*x^4
  let g (x : ℝ) := t^2 * slope x - slope (t*x) * t - (2*t^2*(1-t^2)/3)*x^3
  have m : MonotoneOn f (Set.Icc 0 1) := by
    have c : Continuous f :=
      ((continuous_const.mul twice_cont).sub (twice_cont.comp (continuous_const.mul continuous_id'))).sub
        (continuous_const.mul (continuous_id'.pow _))
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _) c.continuousOn
    · intro y hy
      rw [interior_Icc] at hy ⊢
      have l : t*y < 1 := by nlinarith [hy.1,hy.2]
      have s := (twice_deriv (mul_nonneg ht.le hy.1.le) l).comp y
        ((hasDerivAt_id' y).const_mul t)
      simp only [mul_one] at s
      have a := ((twice_deriv hy.1.le hy.2).const_mul (t^2)).sub s
      apply HasDerivAt.hasDerivWithinAt
      convert a.sub (((hasDerivAt_id' y).pow 4).const_mul (t^2*(1-t^2)/6)) using 1
      · rfl
      unfold g; ring
    intro y hy
    rw [interior_Icc] at hy
    unfold g
    nlinarith [mul_nonneg ht.le (slope_bound ht h hy.1.le hy.2)]
  have v := m (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx,k⟩ hx
  have eq : f 0 = 0 := by simp [f,twice]
  rw [eq] at v
  unfold f at v
  linarith only [v]

private theorem binary_div (w : Bool → ℝ) (hw : validLaw w) :
    relEntropy w uniformBit = twice (w true - w false) / 2 := by
  have e : w false + w true = 1 := by simpa [Fintype.sum_bool,add_comm] using hw.2
  have a : 1 + (w true - w false) = 2 * w true := by linarith
  have b : 1 - (w true - w false) = 2 * w false := by linarith
  rw [relEntropy,Fintype.sum_bool,twice,a,b]
  norm_num [uniformBit,div_div_eq_mul_div,mul_comm]
  ring

theorem cfn_stationary {t : ℝ} (ht : 0 < t) (h : t < 1) :
    stationary uniformBit (cfn t) := by
  refine ⟨?_,⟨fun _ => by norm_num [uniformBit],by norm_num [Fintype.sum_bool,uniformBit]⟩,
    fun _ => by norm_num [uniformBit],?_⟩
  · intro x
    refine ⟨fun y => ?_,?_⟩
    · unfold cfn; split <;> linarith
    cases x <;> simp [cfn] <;> ring
  intro y
  cases y <;> simp [cfn,uniformBit] <;> ring

private theorem binary_upper (w : Bool → ℝ) (hw : validLaw w) :
    relEntropy w uniformBit ≤ (w true - w false)^2 := by
  have le (x : Bool) :
      w x * log (w x / uniformBit x) ≤ w x * (2 * w x - 1) := by
    rcases (hw.1 x).eq_or_lt with e|p
    · simp [← e]
    apply mul_le_mul_of_nonneg_left _ p.le
    have e : w x / uniformBit x = 2 * w x := by unfold uniformBit; ring
    rw [e]; exact log_le_sub_one_of_pos (by positivity)
  have v : w true + w false = 1 := by simpa [Fintype.sum_bool] using hw.2
  rw [relEntropy,Fintype.sum_bool]
  nlinarith [le true,le false,congrArg (fun x : ℝ => x^2) v]

theorem binary_sharp {t : ℝ} (ht : 0 < t) (h : t < 1) :
    ∀ w : Bool → ℝ, validLaw w →
    relEntropy (fun y => ∑ x, w x * reversal uniformBit (cfn t) x y) uniformBit ≤
    t^2 * (relEntropy w uniformBit - ((1-t^2)/12) * (relEntropy w uniformBit)^2) := by
  intro w hw
  let q (y : Bool) := ∑ x, w x * reversal uniformBit (cfn t) x y
  have eq : q = mix w (cfn t) := by
    ext y
    cases y <;> simp [q,mix,cfn,uniformBit,reversal] <;> ring
  have v : validLaw q := eq.symm ▸ mix_valid hw (cfn_stationary ht h).1
  have m : q true - q false = t * (w true - w false) := by
    simp [eq,mix,cfn]
    ring
  let x := w true - w false
  have b : |x| ≤ 1 := by
    unfold x
    exact abs_le.mpr ⟨by linarith [hw.le_one false,hw.1 true],
      by linarith [hw.le_one true,hw.1 false]⟩
  have a : ∀ z, twice |z| = twice z := by
    intro z
    rcases le_total 0 z with e|e
    · rw [abs_of_nonneg e]
    rw [abs_of_nonpos e]
    simp [twice,sub_eq_add_neg,add_comm]
  have k := twice_bound ht h (abs_nonneg x) b
  rw [a,show |x|^4 = x^4 by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul],← abs_of_pos ht,← abs_mul,a] at k
  rw [abs_of_pos ht] at k
  rw [binary_div _ v,binary_div _ hw,m]
  unfold x at k
  have z : 0 ≤ relEntropy w uniformBit := kl_nonneg hw (cfn_stationary ht h).2.1
    (fun i _ => (cfn_stationary ht h).2.2.1 i)
  have j := pow_le_pow_left₀ z (binary_upper w hw) 2
  have c : 0 ≤ 1-t^2 := by nlinarith
  have w0 := mul_le_mul_of_nonneg_left j (mul_nonneg (sq_nonneg t) c)
  rw [binary_div _ hw] at w0
  linarith only [w0,k]

theorem binary_contract {t : ℝ} (ht : 0 < t) (h : t < 1) :
    contractsEntropy uniformBit (cfn t) (t^2) := by
  intro w hw
  refine (binary_sharp ht h w hw).trans ?_
  have c : 0 ≤ 1-t^2 := by nlinarith
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)

end SplitRecall
