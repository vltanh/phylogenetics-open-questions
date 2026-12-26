module
public import YuleFit.TailDirectionIntegral
public import YuleFit.BetaDecay
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open Filter

lemma tail_correction_tendsto_zero (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    Tendsto (fun k : ℕ => tailCorrection a θ k) atTop (nhds 0) := by
  have limit := continuous_beta_tendsto_zero (tailPower (tailRatio a) θ)
    (power_kernel_continuous (tailRatio a) θ (tail_ratio_positive a ha hb))
  simpa only [tailCorrection,tailIntegral,mul_zero] using limit.const_mul (H a θ)

lemma direction_continuous_on (c θ dc y : ℝ) (hc : 0<c) :
    ContinuousOn (tailDirection c θ dc y) (Set.Icc (0:ℝ) 1) := by
  intro z hz
  have positive : 0<1+c*z := by nlinarith [mul_nonneg hc.le hz.1]
  exact (tail_direction_contDiff c θ dc y z positive).continuousAt.continuousWithinAt

lemma score_residual_tendsto_zero (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    Tendsto (fun k : ℕ => dirScore a θ x y k-atomDirection a θ x y k) atTop (nhds 0) := by
  have numerator := continuous_beta_tendsto_zero (tailDirection (tailRatio a) θ (-x/a^2) y)
    (direction_continuous_on _ _ _ _ (tail_ratio_positive a ha hb))
  have denominator : Tendsto (fun k : ℕ => 1+tailCorrection a θ k) atTop (nhds 1) := by
    simpa only [add_zero] using (tail_correction_tendsto_zero a θ ha hb).const_add 1
  have quotient := numerator.div denominator (by norm_num : (1:ℝ)≠0)
  have zero := by simpa only [zero_div] using quotient
  refine zero.congr' (Eventually.of_forall fun k => ?_)
  change (∫ z : ℝ in 0..1,tailDirection (tailRatio a) θ (-x/a^2) y z*(1-z)^k)/
    (1+tailCorrection a θ k)=dirScore a θ x y k-atomDirection a θ x y k
  rw [score_tail_decomposition a θ x y ha hb hθ k,
    correction_direction_integral a θ x y ha hb k]
  ring

lemma affine_direction_integrals_zero (a θ x y c d : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (hh : ∀ k : ℕ,1≤k → dirScore a θ x y k=c+d*(k+1:ℝ)) :
    ∀ k : ℕ, (∫ z : ℝ in 0..1,tailDirection (tailRatio a) θ (-x/a^2) y z*(1-z)^(k+1))=0 := by
  let A := c+2*d-x*((θ+1)/a-1/(1-a))-y*Real.log a
  let B := d+x/(1-a)
  have identity (k : ℕ) : dirScore a θ x y (k+1)-atomDirection a θ x y (k+1)=A+B*(k:ℝ) := by
    rw [hh (k+1) (by omega)]
    dsimp [atomDirection,A,B]
    push_cast
    ring
  have shifted := (score_residual_tendsto_zero a θ x y ha hb hθ).comp (tendsto_add_atTop_nat 1)
  have limit : Tendsto (fun k : ℕ => A+B*(k:ℝ)) atTop (nhds 0) :=
    shifted.congr' (Eventually.of_forall identity)
  obtain ⟨zeroA,zeroB⟩ := affine_limit_zero A B limit
  intro k
  have residual : dirScore a θ x y (k+1)-atomDirection a θ x y (k+1)=0 := by
    rw [identity,zeroA,zeroB,zero_mul,add_zero]
  have divided : (∫ z : ℝ in 0..1,tailDirection (tailRatio a) θ (-x/a^2) y z*(1-z)^(k+1))/
      (1+tailCorrection a θ (k+1))=0 := by
    calc _ = dirScore a θ x y (k+1)-atomDirection a θ x y (k+1) := by
           rw [score_tail_decomposition a θ x y ha hb hθ (k+1),
             correction_direction_integral a θ x y ha hb (k+1)]
           ring
         _ = 0 := residual
  exact (div_eq_zero_iff.mp divided).resolve_right
    (tail_normalizer_positive a θ ha hb hθ (k+1)).ne'

/-- The manuscript's first/third inverse-size coefficient argument in the literal mixture model. -/
theorem affine_forces_coefficients_core (a θ x y c d : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (hh : ∀ k : ℕ,1≤k → dirScore a θ x y k=c+d*(k+1:ℝ)) :
    dH a θ x y=0 ∧ dC3 a θ x y=0 := by
  let C := tailRatio a
  let dc := -x/a^2
  let f := tailDirection C θ dc y
  have hc : 0<C := tail_ratio_positive a ha hb
  have regular (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : ContDiffAt ℝ 3 f z := by
    have pos : 0<1+C*z := by nlinarith [mul_nonneg hc.le hz.1]
    exact tail_direction_contDiff C θ dc y z pos
  obtain ⟨constant,third⟩ := vanishing_beta_coefficients f regular
    (affine_direction_integrals_zero a θ x y c d ha hb hθ hh)
  have relation : θ*dc+C*y=0 := by
    change tailDirection C θ dc y 0=0 at constant
    rwa [tail_direction_zero] at constant
  have first : dH a θ x y=0 := by
    convert relation using 1
    dsimp [dc,C,tailRatio,dH]
    ring
  have derivative : deriv f 0=0 := by
    change deriv (tailDirection C θ dc y) 0=0
    rw [tail_direction_first_zero,relation,mul_zero]
  have second := third derivative
  have Hvalue : H a θ=θ*C := by dsimp [C,tailRatio,H]; ring
  have secondValue : deriv (deriv f) 0=(H a θ)^3*y/θ^2 := by
    change deriv (deriv (tailDirection C θ dc y)) 0=_
    rw [tail_direction_second_zero,Hvalue]
    calc _ = (θ*C)^3*y/θ^2+3*(θ*C)^2*(1-1/θ)*(θ*dc+C*y) := by
           field_simp [hθ.ne'] <;> ring
         _ = (θ*C)^3*y/θ^2 := by rw [relation]; ring
  refine ⟨first,?_⟩
  calc dC3 a θ x y = (H a θ)^3*y/θ^2 := by simp only [dC3,first,mul_zero,zero_mul,zero_add,add_zero]
       _ = deriv (deriv f) 0 := secondValue.symm
       _ = 0 := second

end YuleFit
