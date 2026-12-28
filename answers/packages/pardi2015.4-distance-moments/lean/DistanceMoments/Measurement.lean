module

public import DistanceMoments.Sensor
public import DistanceMoments.Product

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X H Ω : Type} [Fintype H] [MeasurableSpace Ω]
open MeasureTheory
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → Metric X} {Q : Quartet X} {p : H → ℝ} {Z : Switch H → Metric X}


omit [Fintype H] [IsProbabilityMeasure μ] in
lemma plus_int {f g : Ω → ℝ} (a : Integrable f μ) (b : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := a.add b

lemma CenteredError.center (b : CenteredError μ ε Q) (p : H → ℝ) (Z : Switch H → Metric X) :
    observedMean μ ε p Z = mean p Z := by
  funext xy
  unfold observedMean mean
  refine congrArg (expect p) (funext (fun s => ?_))
  simp only [Pi.add_apply,integral_add (integrable_const _) (b.marginal xy),b.zero_mean,
    add_zero,integral_const,probReal_univ,one_smul]

omit [Fintype H] [IsProbabilityMeasure μ] in
lemma CenteredError.linear (b : CenteredError μ ε Q) :
    Integrable (fun w => Q.eval (ε w)) μ ∧ (∫ w, Q.eval (ε w) ∂μ) = 0 := by
  let a := b.marginal (Q.leaves 0,Q.leaves 1)
  let c := b.marginal (Q.leaves 2,Q.leaves 3)
  let d := b.marginal (Q.leaves 0,Q.leaves 2)
  let e := b.marginal (Q.leaves 1,Q.leaves 3)
  refine ⟨(plus_int a c).sub (plus_int d e),?_⟩
  unfold Quartet.eval
  rw [integral_sub (plus_int a c) (plus_int d e),integral_add a c,integral_add d e]
  simp only [b.zero_mean,add_zero,sub_zero]

omit [Fintype H] in
lemma CenteredError.pow2 (b : CenteredError μ ε Q) (x : ℝ) :
    (∫ w, (x + Q.eval (ε w))^2 ∂μ) = x^2 + (errorMoments μ ε Q).v := by
  have m (y : ℝ) : (x+y)^2 = x^2 + (2*x)*y + y^2 := by ring
  simp only [m,integral_add (plus_int (integrable_const (x^2)) (b.linear.1.const_mul (2*x))) b.second,
    integral_add (integrable_const (x^2)) (b.linear.1.const_mul (2*x)),integral_const_mul,b.linear.2,
    mul_zero,add_zero,integral_const,probReal_univ,one_smul]
  rfl

omit [Fintype H] in
lemma CenteredError.pow3 (b : CenteredError μ ε Q) (x : ℝ) :
    (∫ w, (x + Q.eval (ε w))^3 ∂μ) =
      x^3 + 3 * (errorMoments μ ε Q).v * x + (errorMoments μ ε Q).t := by
  have m (y : ℝ) : (x+y)^3 = x^3 + ((3*x^2)*y + ((3*x)*y^2 + y^3)) := by ring
  have a := b.linear.1.const_mul (3*x^2)
  have c := b.second.const_mul (3*x)
  simp only [m,integral_add (integrable_const (x^3)) (plus_int a (plus_int c b.third)),
    integral_add a (plus_int c b.third),integral_add c b.third,integral_const_mul,b.linear.2,
    mul_zero,zero_add,integral_const,probReal_univ,one_smul,errorMoments]
  ring

omit [Fintype H] in
lemma CenteredError.pow4 (b : CenteredError μ ε Q) (x : ℝ) :
    (∫ w, (x + Q.eval (ε w))^4 ∂μ) =
      x^4 + 6 * (errorMoments μ ε Q).v * x^2 +
        4 * (errorMoments μ ε Q).t * x + (errorMoments μ ε Q).q := by
  have m (y : ℝ) : (x+y)^4 = x^4 + ((4*x^3)*y + ((6*x^2)*y^2 + ((4*x)*y^3 + y^4))) := by ring
  have a := b.linear.1.const_mul (4*x^3)
  have c := b.second.const_mul (6*x^2)
  have d := b.third.const_mul (4*x)
  simp only [m,integral_add (integrable_const (x^4)) (plus_int a (plus_int c (plus_int d b.fourth))),
    integral_add a (plus_int c (plus_int d b.fourth)),integral_add c (plus_int d b.fourth),
    integral_add d b.fourth,integral_const_mul,b.linear.2,mul_zero,zero_add,
    integral_const,probReal_univ,one_smul,errorMoments]
  ring

omit [Fintype H] in
lemma CenteredError.mixed (b : CenteredError μ ε Q) (x y : ℝ) (xy : X × X) :
    (∫ w, (x + ε w xy) * (y + Q.eval (ε w)) ∂μ) =
      x*y + (errorMoments μ ε Q).g xy := by
  have f (a d : ℝ) : (x + a)*(y + d) = x*y + (x*d + (y*a + a*d)) := by ring
  have a := b.linear.1.const_mul x
  have c := (b.marginal xy).const_mul y
  have d := b.cross xy
  simp only [f,integral_add (integrable_const (x*y)) (plus_int a (plus_int c d)),
    integral_add a (plus_int c d),integral_add c d,integral_const_mul,b.linear.2,b.zero_mean,
    mul_zero,zero_add,integral_const,probReal_univ,one_smul]
  rfl

end
end DistanceMoments
