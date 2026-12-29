module

public import InheritanceMoments.MixtureDefs
public import InheritanceMoments.Engine
public import InheritanceMoments.Sites

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem fixed_mixed (x : unitInterval) (a b : ℕ) :
    mixedMoment (fixedLaw x) a b = (x : ℝ)^a * (1 - (x : ℝ))^b := by
  exact integral_dirac (fun p : unitInterval => (p : ℝ)^a * (1 - (p : ℝ))^b) x

theorem mixture_probability {C I : Type*} [Fintype C] [Fintype I]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1) (μ : C → I → Law) :
    IsProbabilityMeasure (mixture w μ) := by
  constructor
  simp [mixture]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hw c), ht]
  simp

theorem mixture_moment {C I : Type*} [Fintype C] [Fintype I]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (μ : C → I → Law) (a b : I → ℕ) :
    (∫ p, monomial a b p ∂mixture w μ) =
      ∑ c, w c * ∏ i, mixedMoment (μ c i) (a i) (b i) := by
  unfold mixture
  rw [integral_finsetSum_measure (fun c _ =>
    (monomial_integrable (independentLaw (μ c)) a b).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro c _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw c), smul_eq_mul, ← joint_independent]
  rfl

theorem mixture_layers {C I S : Type*} [Fintype C] [Fintype I]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1) (μ : C → I → Law)
    (ls : List (Layer I S)) (r : S → ℝ) (x : S) (j : I → ℕ) :
    (∫ p, runLayers p ls r x * monomial j 0 p ∂mixture w μ) =
      ((compileLayers ls r x).map (meanAtom w μ j)).sum := by
  let ν : JointLaw I := ⟨mixture w μ, mixture_probability hw ht μ⟩
  change (∫ p, runLayers p ls r x * monomial j 0 p ∂(ν : Measure (I → unitInterval))) = _
  rw [msci_average]
  have he (a b : I → ℕ) : jointMoment ν a b =
      ∑ c, w c * ∏ i, mixedMoment (μ c i) (a i) (b i) := mixture_moment hw μ a b
  simp_rw [he]
  conv_rhs => rw [← List.ofFn_get (compileLayers ls r x), List.map_ofFn, List.sum_ofFn]
  rfl

theorem layers_continuous {I S : Type*} [Fintype I] (ls : List (Layer I S))
    (r : S → ℝ) (x : S) :
    Continuous (fun p => runLayers p ls r x) := by
  simp_rw [layer_expansion]
  exact continuous_finsetSum _ (fun _ _ => continuous_const.mul (monomial_continuous _ _))

/-- Integrated alignment likelihood and raw posterior numerators for a finite
mixture, from the conditional Fourier coordinates of the fixed-p model. -/
theorem msci_dna {C I J S : Type*} [Fintype C] [Fintype I] [Fintype J] [DecidableEq J]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1) (μ : C → I → Law)
    (ls : (J → DNA) → List (Layer I S)) (r : (J → DNA) → S → ℝ)
    (x : S) (P : (I → unitInterval) → (J → DNA) → ℝ)
    (h : ∀ p k, transform (P p) k = runLayers p (ls k) (r k) x)
    (y : J → DNA) (j : I → ℕ) :
    (∫ p, P p y * monomial j 0 p ∂mixture w μ) =
      (∑ k, ((compileLayers (ls k) (r k) x).map (meanAtom w μ j)).sum *
        pattern k y) / 4 ^ Fintype.card J := by
  have := mixture_probability hw ht μ
  have he (p : I → unitInterval) :
      P p y * monomial j 0 p =
        (∑ k, runLayers p (ls k) (r k) x * monomial j 0 p *
          pattern k y) / 4 ^ Fintype.card J := by
    conv_lhs => rw [← inversion (P p) y]
    simp_rw [h p, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [he]
  have hi (k : J → DNA) : Integrable (fun p => runLayers p (ls k) (r k) x *
      monomial j 0 p * pattern k y) (mixture w μ) := by
    simpa only [integrableOn_univ, Pi.mul_def] using
      (ContinuousOn.integrableOn_compact (μ := mixture w μ) isCompact_univ
        (((layers_continuous (ls k) (r k) x).mul (monomial_continuous j 0)).mul
          (continuous_const (y := pattern k y))).continuousOn)
  rw [integral_div, integral_finsetSum _ (fun k _ => hi k)]
  simp_rw [integral_mul_const, mixture_layers hw ht μ]

end

end InheritanceMoments
