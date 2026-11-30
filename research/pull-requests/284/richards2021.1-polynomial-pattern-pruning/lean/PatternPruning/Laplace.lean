import Mathlib

set_option autoImplicit false

namespace PatternPruning

noncomputable section

open MeasureTheory
open scoped BigOperators

def waitKernel (γ w t : ℝ) : ℝ := γ * Real.exp (-(γ + w) * t)

theorem waitKernel_integrable (γ w : ℝ) (hγ : 0 < γ) (hw : 0 ≤ w) :
    IntegrableOn (waitKernel γ w) (Set.Ioi 0) := by
  exact (integrableOn_exp_mul_Ioi (a := -(γ + w)) (by linarith) 0).const_mul γ

/-- The exact Laplace transform, proved as an actual improper integral. -/
theorem waitKernel_integral (γ w : ℝ) (hγ : 0 < γ) (hw : 0 ≤ w) :
    (∫ t : ℝ in Set.Ioi 0, waitKernel γ w t) = γ / (γ + w) := by
  unfold waitKernel
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(γ + w) < 0)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]

variable {ι : Type*} [Fintype ι]

def positiveOrthant : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => volume.restrict (Set.Ioi (0 : ℝ)))

def priorDensity (γ t : ι → ℝ) : ℝ :=
  ∏ j, γ j * Real.exp (-γ j * t j)

def exponentialMonomial (w t : ι → ℝ) : ℝ :=
  ∏ j, Real.exp (-w j * t j)

def productKernel (γ w t : ι → ℝ) : ℝ :=
  ∏ j, waitKernel (γ j) (w j) (t j)

theorem exponentialMonomial_eq_exp (w t : ι → ℝ) :
    exponentialMonomial w t = Real.exp (-(∑ j, w j * t j)) := by
  unfold exponentialMonomial
  rw [← Real.exp_sum]
  congr 1
  simp only [neg_mul, Finset.sum_neg_distrib]

theorem density_mul_monomial (γ w t : ι → ℝ) :
    priorDensity γ t * exponentialMonomial w t = productKernel γ w t := by
  unfold priorDensity exponentialMonomial productKernel waitKernel
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_assoc, ← Real.exp_add]
  have he : -γ j * t j + -w j * t j = -(γ j + w j) * t j := by ring
  rw [he]

/-- Multiplying site likelihoods before integrating adds exponent vectors. -/
theorem exponentialMonomial_mul (v w t : ι → ℝ) :
    exponentialMonomial v t * exponentialMonomial w t =
      exponentialMonomial (fun j => v j + w j) t := by
  unfold exponentialMonomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Real.exp_add]
  congr 1
  ring

theorem productKernel_integrable (γ w : ι → ℝ)
    (hγ : ∀ j, 0 < γ j) (hw : ∀ j, 0 ≤ w j) :
    Integrable (productKernel γ w) (positiveOrthant (ι := ι)) := by
  exact Integrable.fintype_prod (fun j => waitKernel_integrable (γ j) (w j) (hγ j) (hw j))

/-- Independent positive waiting times factor the multivariate integral. -/
theorem productKernel_integral (γ w : ι → ℝ)
    (hγ : ∀ j, 0 < γ j) (hw : ∀ j, 0 ≤ w j) :
    (∫ t, productKernel γ w t ∂(positiveOrthant (ι := ι))) =
      ∏ j, γ j / (γ j + w j) := by
  unfold productKernel positiveOrthant
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact waitKernel_integral (γ j) (w j) (hγ j) (hw j)

theorem priorDensity_integral (γ : ι → ℝ) (hγ : ∀ j, 0 < γ j) :
    (∫ t, priorDensity γ t ∂(positiveOrthant (ι := ι))) = 1 := by
  have h := productKernel_integral γ (fun _ => 0) hγ (fun _ => le_rfl)
  have he : productKernel γ (fun _ => 0) = priorDensity γ := by
    funext t
    simp only [productKernel, waitKernel, priorDensity, add_zero]
  rw [he] at h
  calc
    _ = ∏ j, γ j / (γ j + 0) := h
    _ = 1 := by
      apply Finset.prod_eq_one
      intro j _
      simp only [add_zero, div_self (hγ j).ne']

/-- Every finite signed exponential expansion can be integrated exactly.
Coefficients may be negative; absolute integrability is established first. -/
theorem finite_exponential_prior_integral {κ : Type*} [Fintype κ]
    (γ : ι → ℝ) (coefficient : κ → ℝ) (w : κ → ι → ℝ)
    (hγ : ∀ j, 0 < γ j) (hw : ∀ a j, 0 ≤ w a j) :
    (∫ t, priorDensity γ t * (∑ a, coefficient a * exponentialMonomial (w a) t)
      ∂(positiveOrthant (ι := ι))) =
      ∑ a, coefficient a * ∏ j, γ j / (γ j + w a j) := by
  have hpoint (t : ι → ℝ) :
      priorDensity γ t * (∑ a, coefficient a * exponentialMonomial (w a) t) =
        ∑ a, coefficient a * productKernel γ (w a) t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← density_mul_monomial]
    ring
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ (fun a _ =>
    (productKernel_integrable γ (w a) hγ (hw a)).const_mul (coefficient a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul, productKernel_integral γ (w a) hγ (hw a)]

end

end PatternPruning
