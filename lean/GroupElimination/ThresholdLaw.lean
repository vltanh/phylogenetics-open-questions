module
public import GroupElimination.ExamplesComb
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GroupElimination

/-- A symmetric pair of Bernoulli parameters gives one Pascal splitting kernel. -/
private def conjugates (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : Weights where
  q i j := (x^i*(1-x)^j+(1-x)^i*x^j)/2
  unit := by norm_num
  symm i j := by ring
  nonneg i j := by have h := sub_nonneg.mpr hx'; positivity
  pascal i j := by simp only [pow_succ]; ring

private def blend (A B : Weights) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Weights where
  q i j := (1-p)*A.q i j + p*B.q i j
  unit := by rw [A.unit,B.unit]; ring
  symm i j := by rw [A.symm i j,B.symm i j]
  nonneg i j := add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (A.nonneg i j)) (mul_nonneg hp (B.nonneg i j))
  pascal i j := by rw [A.pascal i j,B.pascal i j]; ring

/-- The root lies in a rational interval separating it from the canonical moments. -/
theorem threshold_parameters : ∃ u : ℝ, 176/1000 ≤ u ∧ u ≤ 177/1000 ∧
    10*u^3-15*u^2+8*u-1=0 := by
  let f (u : ℝ) := 10*u^3-15*u^2+8*u-1
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨u, ⟨lo,hi⟩, hu⟩ := intermediate_value_Icc (a:=(176/1000:ℝ)) (b:=177/1000)
    (by norm_num) hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f (176/1000)) (f (177/1000)) by
      constructor <;> norm_num [f])
  exact ⟨u,lo,hi,hu⟩

/-- The endpoints and an interior conjugate pair realize the prescribed moments with positive weights. -/
theorem threshold_weights {u : ℝ} (lo : 176/1000 ≤ u) (hi : u ≤ 177/1000) :
    ∃ W : Weights, (∀ i j, 0 < W.q i j) ∧ W.q 1 1 = u ∧ W.q 2 2 = (175*u^2+22*u-3)/176 := by
  let v := (175*u^2+22*u-3)/176
  have hu : 0 < u := by linarith
  have hU : u^2 ≤ (177/1000:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 177/1000+u by linarith)]
  have low : u^2 ≤ v := by dsimp [v]; nlinarith
  have up : 4*v ≤ u := by dsimp [v]; nlinarith
  have hv : 0 < v := lt_of_lt_of_le (sq_pos_of_pos hu) low
  let d := v/u
  have hd : 0 < d := div_pos hv hu
  have hd' : 4*d ≤ 1 := by dsimp [d]; rw [← mul_div_assoc, div_le_iff₀ hu]; linarith
  let s := Real.sqrt (1-4*d)
  have hs : s^2 = 1-4*d := Real.sq_sqrt (by linarith)
  have hs' : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by nlinarith
  let x := (1-s)/2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx' : x ≤ 1 := by dsimp [x]; linarith
  have hxv : x*(1-x) = d := by dsimp [x]; nlinarith only [hs]
  let p := u^2/v
  have hp : 0 ≤ p := (div_nonneg (sq_nonneg u) hv.le)
  have hp' : p ≤ 1 := (div_le_iff₀ hv).mpr (by linarith)
  let W := blend comb (conjugates x hx hx') p hp hp'
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i j
    have hxp : 0 < x := pos_of_mul_pos_left (hxv.symm ▸ hd : 0 < x*(1-x)) (sub_nonneg.mpr hx')
    have hyp : 0 < 1-x := pos_of_mul_pos_right (hxv.symm ▸ hd : 0 < x*(1-x)) hx
    have hpp : 0 < p := div_pos (sq_pos_of_pos hu) hv
    apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp') (comb.nonneg i j))
    exact mul_pos hpp (show 0 < (x^i*(1-x)^j+(1-x)^i*x^j)/2 by positivity)
  · change (1-p)*0 + p*((x^1*(1-x)^1+(1-x)^1*x^1)/2) = u
    rw [show (x^1*(1-x)^1+(1-x)^1*x^1)/2 = x*(1-x) by ring,hxv]
    dsimp [p,d]
    field_simp [hu.ne',hv.ne']
    ring
  · change (1-p)*0 + p*((x^2*(1-x)^2+(1-x)^2*x^2)/2) = v
    rw [show (x^2*(1-x)^2+(1-x)^2*x^2)/2 = (x*(1-x))^2 by ring,hxv]
    dsimp [p,d]
    field_simp [hu.ne',hv.ne']
    ring

end GroupElimination
