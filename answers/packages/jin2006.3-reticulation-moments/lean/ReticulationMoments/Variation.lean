module

public import ReticulationMoments.Rules

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

lemma integrate_quadratic (ν : ProbabilityMeasure Probability) (a b c : ℝ) :
    (∫ t, a + b * (t : ℝ) + c * (t : ℝ)^2 ∂(ν : Measure Probability)) =
      a + b * marginalMoment ν 1 + c * marginalMoment ν 2 := by
  rw [integral_add (compact_int ν (by fun_prop)) (compact_int ν (by fun_prop)),
    integral_add (compact_int ν (by fun_prop)) (compact_int ν (by fun_prop))]
  simp [integral_const_mul,marginalMoment]

lemma variance_nonneg (ν : ProbabilityMeasure Probability) :
    0 ≤ marginalMoment ν 2 - (marginalMoment ν 1)^2 := by
  let m := marginalMoment ν 1
  have r : 0 ≤ ∫ t, m^2 + (-2*m) * (t : ℝ) + 1 * (t : ℝ)^2 ∂(ν : Measure Probability) := by
    apply integral_nonneg
    intro t
    change 0 ≤ m^2 + -2*m * (t : ℝ) + 1 * (t : ℝ)^2
    nlinarith [sq_nonneg ((t : ℝ) - m)]
  rw [integrate_quadratic] at r
  dsimp [m] at r
  linarith

lemma two_difference {A B : Type} (ν : ProbabilityMeasure Probability)
    (p : Bool → A → ℝ) (q : Bool → B → ℝ) (a : A) (b : B) :
    twoSiteLaw ν p q a b - fixedTwoSiteLaw (marginalMoment ν 1) p q a b =
      (marginalMoment ν 2 - (marginalMoment ν 1)^2) *
        (p false a - p true a) * (q false b - q true b) := by
  let dp := p true a - p false a
  let dq := q true b - q false b
  have e : twoSiteLaw ν p q a b =
      ∫ t, p false a * q false b + (dp * q false b + p false a * dq) * (t : ℝ) +
        (dp * dq) * (t : ℝ)^2 ∂(ν : Measure Probability) := by
    unfold twoSiteLaw
    congr 1
    funext t
    dsimp [dp,dq]
    ring
  rw [e,integrate_quadratic]
  dsimp [dp,dq,fixedTwoSiteLaw]
  ring

theorem two_site_tv {A B : Type} [Fintype A] [Fintype B]
    (ν : ProbabilityMeasure Probability) (p : Bool → A → ℝ) (q : Bool → B → ℝ) :
    tv (fun x : A × B => twoSiteLaw ν p q x.1 x.2)
       (fun x : A × B => fixedTwoSiteLaw (marginalMoment ν 1) p q x.1 x.2)
       = 2 * (marginalMoment ν 2 - (marginalMoment ν 1)^2) *
          tv (p false) (p true) * tv (q false) (q true) := by
  unfold tv
  rw [Fintype.sum_prod_type]
  simp_rw [two_difference, abs_mul, abs_of_nonneg (variance_nonneg ν), ← mul_sum, ← sum_mul, ← mul_sum]
  ring

end

end ReticulationMoments.Proof
