module

public import AugistLikelihood.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

private lemma exponentialTerm (t r d c : ℝ) (hr : d < r) :
    (∫ u in 0..t, r * Real.exp (-r * u) * (c * Real.exp (-d * (t-u)))) =
      (c * r / (r - d)) * (Real.exp (-d * t) - Real.exp (-r * t)) := by
  let F := fun u : ℝ => -(c * r / (r - d)) * Real.exp (-r * u + -d * (t-u))
  have hf : ∀ u : ℝ, HasDerivAt F
      (r * Real.exp (-r * u) * (c * Real.exp (-d * (t-u)))) u := by
    intro u
    have h := ((((hasDerivAt_id' u).const_mul (-r)).add
      (((hasDerivAt_id' u).const_sub t).const_mul (-d))).exp).const_mul (-(c * r / (r-d)))
    convert h using 1
    rw [Pi.add_apply, Real.exp_add]
    have ne := (sub_pos.mpr hr).ne'
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (fun x _ => hf x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F]
  ring

/-- `thm:integral` Integrating the first event of a pure death process. -/
theorem deathTransitionIntegral (rates : Finset ℕ) (coeff : ℕ → ℝ)
    (time rate : ℝ) (ht : 0 ≤ time) (hr : ∀ d ∈ rates, (d : ℝ) < rate) :
    (∫ u in 0..time,
      rate * Real.exp (-rate * u) *
        (∑ d ∈ rates, coeff d * Real.exp (-(d : ℝ) * (time-u)))) =
      ∑ d ∈ rates, (coeff d * rate / (rate - (d : ℝ))) *
        (Real.exp (-(d : ℝ) * time) - Real.exp (-rate * time)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · exact sum_congr rfl fun d hd => exponentialTerm time rate d _ (hr d hd)
  · exact fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _

end AugistLikelihood
