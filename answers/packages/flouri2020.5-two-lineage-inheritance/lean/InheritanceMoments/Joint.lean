module

public import InheritanceMoments.LawDefs
public import InheritanceMoments.Moments

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem monomial_nonneg {I : Type*} [Fintype I] (a b : I → ℕ)
    (p : I → unitInterval) : 0 ≤ monomial a b p := by
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg (pow_nonneg (p i).property.1 _) (pow_nonneg (sub_nonneg.mpr (p i).property.2) _)

theorem monomial_add {I : Type*} [Fintype I] (a b x y : I → ℕ)
    (p : I → unitInterval) :
    monomial a b p * monomial x y p = monomial (a+x) (b+y) p := by
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.add_apply, pow_add]
  ring

theorem monomial_continuous {I : Type*} [Fintype I] (a b : I → ℕ) :
    Continuous (monomial a b) := by
  unfold monomial
  fun_prop

theorem monomial_integrable {I : Type*} [Fintype I] (μ : JointLaw I)
    (a b : I → ℕ) : Integrable (monomial a b) (μ : Measure (I → unitInterval)) := by
  simpa only [integrableOn_univ] using
    (ContinuousOn.integrableOn_compact (μ := (μ : Measure (I → unitInterval)))
      isCompact_univ (monomial_continuous a b).continuousOn)

theorem joint_nonneg {I : Type*} [Fintype I] (μ : JointLaw I) (a b : I → ℕ) :
    0 ≤ jointMoment μ a b := integral_nonneg (monomial_nonneg a b)

theorem joint_independent {I : Type*} [Fintype I] (μ : I → Law) (a b : I → ℕ) :
    jointMoment (independentLaw μ) a b = ∏ i, mixedMoment (μ i) (a i) (b i) := by
  exact integral_fintype_prod_eq_prod (μ := fun i => (μ i : Measure unitInterval))
    (fun i (p : unitInterval) => (p : ℝ) ^ a i * (1 - (p : ℝ)) ^ b i)

theorem average_expansion {I S : Type*} [Fintype I] [Fintype S] (μ : JointLaw I)
    (a b : S → I → ℕ) (c u : S → ℝ) (j : I → ℕ) :
    averaged μ a b c u j =
      ∑ s, c s * Real.exp (-u s) * jointMoment μ (a s + j) (b s) := by
  unfold averaged expansion
  simp_rw [Finset.sum_mul]
  have he (s : S) (p : I → unitInterval) :
      c s * Real.exp (-u s) * monomial (a s) (b s) p * monomial j 0 p =
        c s * Real.exp (-u s) * monomial (a s+j) (b s) p := by
    rw [mul_assoc, monomial_add, add_zero]
  simp_rw [he]
  rw [integral_finsetSum _ (fun s _ => (monomial_integrable μ (a s+j) (b s)).const_mul _)]
  simp only [jointMoment, integral_const_mul]

theorem product_expansion {I S : Type*} [Fintype I] [Fintype S]
    (μ : I → Law) (a b : S → I → ℕ) (c u : S → ℝ) (j : I → ℕ) :
    averaged (independentLaw μ) a b c u j =
      ∑ s, c s * Real.exp (-u s) * ∏ i, mixedMoment (μ i) (a s i + j i) (b s i) := by
  simp only [average_expansion, joint_independent, Pi.add_apply]

theorem independent_equivalence {I S : Type*} [Fintype I] [Fintype S]
    (μ ν : I → Law) (a b : S → I → ℕ) (c u : S → ℝ) (n j : I → ℕ)
    (h : ∀ i, SameMoments (μ i) (ν i) (n i))
    (hcap : ∀ s i, a s i + j i + b s i ≤ n i) :
    averaged (independentLaw μ) a b c u j = averaged (independentLaw ν) a b c u j := by
  rw [product_expansion, product_expansion]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact mixedMoment_eq_of_sameMoments (h i) _ _ (hcap s i)

end

end InheritanceMoments
