import CoalescentPCA.SamplingDefs

noncomputable section
namespace CoalescentPCA
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace

/-- Cramér--Wold plus Mathlib's actual scalar iid central limit theorem. The proposed
limit is specified by its Gaussian scalar projection laws and matching variances;
no vector CLT or final sampling limit is assumed. -/
theorem iid_vector_clt {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (m : E) (Y : Ω' → E)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : AEMeasurable Y P')
    (hL2 : ∀ t : E, MemLp (fun ω => ⟪X 0 ω, t⟫_ℝ) 2 P)
    (hmean : ∀ t : E, (∫ ω, ⟪X 0 ω, t⟫_ℝ ∂P) = ⟪m, t⟫_ℝ)
    (hgauss : ∀ t : E, HasLaw (fun ω => ⟪Y ω, t⟫_ℝ)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω, t⟫_ℝ; P]).toNNReal) P') :
    TendstoInDistribution (normalizedSum X m) atTop Y (fun _ => P) P' := by
  have hXm (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  apply TendstoInDistribution.of_inner hY (fun n => by
    unfold normalizedSum
    fun_prop)
  intro t
  have hi : iIndepFun (fun i ω => ⟪X i ω, t⟫_ℝ) P :=
    hindep.comp (fun _ x => ⟪x, t⟫_ℝ) (fun _ => by fun_prop)
  have he : ∀ i, IdentDistrib (fun ω => ⟪X i ω, t⟫_ℝ)
      (fun ω => ⟪X 0 ω, t⟫_ℝ) P P := by
    intro i
    exact (hident i).comp (by fun_prop)
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (hgauss t) (hL2 t) hi he
  simpa only [normalizedSum, real_inner_smul_left, inner_sub_left, sum_inner, hmean t] using h

/-- The actual folded weak limit follows from the vector CLT and continuous mapping. -/
theorem iid_folded_clt {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (m : E) (Y : Ω' → E) (A B : E →L[ℝ] ℝ) (sign : ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : AEMeasurable Y P')
    (hL2 : ∀ t : E, MemLp (fun ω => ⟪X 0 ω, t⟫_ℝ) 2 P)
    (hmean : ∀ t : E, (∫ ω, ⟪X 0 ω, t⟫_ℝ ∂P) = ⟪m, t⟫_ℝ)
    (hgauss : ∀ t : E, HasLaw (fun ω => ⟪Y ω, t⟫_ℝ)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω, t⟫_ℝ; P]).toNNReal) P') :
    TendstoInDistribution
      (fun n ω => A (normalizedSum X m n ω) + sign * |B (normalizedSum X m n ω)|)
      atTop (fun ω => A (Y ω) + sign * |B (Y ω)|) (fun _ => P) P' := by
  exact (iid_vector_clt P P' X m Y hindep hident hY hL2 hmean hgauss).continuous_comp
    (g := fun z => A z + sign * |B z|) (by fun_prop)

/-- The star model uses a three-way minimum rather than a two-way folded contrast.
This joint weak limit is derived from the actual iid vector CLT. -/
theorem iid_threeway_clt {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (m : E) (Y : Ω' → E) (A B C : E →L[ℝ] ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : AEMeasurable Y P')
    (hL2 : ∀ t : E, MemLp (fun ω => ⟪X 0 ω, t⟫_ℝ) 2 P)
    (hmean : ∀ t : E, (∫ ω, ⟪X 0 ω, t⟫_ℝ ∂P) = ⟪m, t⟫_ℝ)
    (hgauss : ∀ t : E, HasLaw (fun ω => ⟪Y ω, t⟫_ℝ)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω, t⟫_ℝ; P]).toNNReal) P') :
    TendstoInDistribution (fun n ω =>
      (min (A (normalizedSum X m n ω))
          (min (B (normalizedSum X m n ω)) (C (normalizedSum X m n ω))),
       A (normalizedSum X m n ω) + B (normalizedSum X m n ω) + C (normalizedSum X m n ω) -
         min (A (normalizedSum X m n ω))
           (min (B (normalizedSum X m n ω)) (C (normalizedSum X m n ω)))))
      atTop (fun ω =>
        (min (A (Y ω)) (min (B (Y ω)) (C (Y ω))),
         A (Y ω) + B (Y ω) + C (Y ω) - min (A (Y ω)) (min (B (Y ω)) (C (Y ω)))))
      (fun _ => P) P' := by
  exact (iid_vector_clt P P' X m Y hindep hident hY hL2 hmean hgauss).continuous_comp
    (g := fun z => (min (A z) (min (B z) (C z)),
      A z + B z + C z - min (A z) (min (B z) (C z)))) (by fun_prop)

/-- Expansions with o_P(1) remainders transport their genuine weak limits. This is the
interface for the explicitly derived ratio-anchor and recentering remainders. -/
theorem sampling_limit_with_remainder {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X V : ℕ → Ω → ℝ) (Y : Ω' → ℝ)
    (hlimit : TendstoInDistribution X atTop Y (fun _ => P) P')
    (hrem : TendstoInMeasure P (V - X) atTop 0)
    (hmeas : ∀ n, AEMeasurable (V n) P) :
    TendstoInDistribution V atTop Y (fun _ => P) P' := by
  exact tendstoInDistribution_of_tendstoInMeasure_sub V Y hlimit hrem hmeas

/-- Evaluating a two-atom random variable is an exact measure identity. -/
theorem binary_score_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (v0 v1 : ℝ) (f : ℝ → ℝ) :
    (∫ ω, f (binaryScore A v0 v1 ω) ∂P) =
      (1 - P.real A) * f v0 + P.real A * f v1 := by
  classical
  have hf : (fun ω => f (binaryScore A v0 v1 ω)) =
      A.piecewise (fun _ => f v1) (fun _ => f v0) := by
    ext ω
    by_cases h : ω ∈ A <;> simp [binaryScore, Set.piecewise, h]
  rw [hf, integral_piecewise hA (integrable_const _).integrableOn
      (integrable_const _).integrableOn]
  simp only [setIntegral_const, smul_eq_mul, measureReal_compl hA, probReal_univ]
  ring

/-- A convergent majority probability produces the actual two-atom weak limit.
The limit's event can live on a different probability space. -/
theorem binary_score_weak_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (A : ℕ → Set Ω) (A' : Set Ω') (v0 v1 : ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hA' : MeasurableSet A')
    (hprob : Tendsto (fun n => P.real (A n)) atTop (𝓝 (P'.real A'))) :
    TendstoInDistribution (fun n => binaryScore (A n) v0 v1) atTop
      (binaryScore A' v0 v1) (fun _ => P) P' := by
  classical
  have hm (n : ℕ) : AEMeasurable (binaryScore (A n) v0 v1) P := by
    unfold binaryScore
    exact (measurable_const.piecewise (hA n) measurable_const).aemeasurable
  have hm' : AEMeasurable (binaryScore A' v0 v1) P' := by
    unfold binaryScore
    exact (measurable_const.piecewise hA' measurable_const).aemeasurable
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hm hm').2
  intro f
  have hn (n : ℕ) := binary_score_integral P (A n) (hA n) v0 v1 f
  have hz := binary_score_integral P' A' hA' v0 v1 f
  simpa only [hn, hz] using
    ((tendsto_const_nhds.sub hprob).mul_const (f v0)).add (hprob.mul_const (f v1))

/-- Two-atom transport for the observed score, with the actual weak law and an
explicit almost-sure two-state approximation. -/
theorem score_two_atom_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (A : ℕ → Set Ω) (A' : Set Ω') (v0 v1 : ℝ) (V : ℕ → Ω → ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hA' : MeasurableSet A')
    (hprob : Tendsto (fun n => P.real (A n)) atTop (𝓝 (P'.real A')))
    (hmeas : ∀ n, AEMeasurable (V n) P)
    (happrox : ∀ᵐ ω ∂P, Tendsto
      (fun n => V n ω - binaryScore (A n) v0 v1 ω) atTop (𝓝 0)) :
    TendstoInDistribution V atTop (binaryScore A' v0 v1) (fun _ => P) P' := by
  classical
  have hm (n : ℕ) : AEMeasurable (binaryScore (A n) v0 v1) P := by
    unfold binaryScore
    exact (measurable_const.piecewise (hA n) measurable_const).aemeasurable
  apply sampling_limit_with_remainder P P' (fun n => binaryScore (A n) v0 v1)
    V (binaryScore A' v0 v1) (binary_score_weak_limit P P' A A' v0 v1 hA hA' hprob)
  · apply tendstoInMeasure_of_tendsto_ae (fun n => ((hmeas n).sub (hm n)).aestronglyMeasurable)
    exact happrox
  · exact hmeas

/-- A positive mixing weight and two distinct atoms give positive actual quadratic
variation about the mean, hence a nondegenerate limiting distribution. -/
theorem binary_score_variation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (v0 v1 : ℝ) :
    (∫ ω, (binaryScore A v0 v1 ω - ((1 - P.real A) * v0 + P.real A * v1)) ^ 2 ∂P) =
      P.real A * (1 - P.real A) * (v1 - v0) ^ 2 := by
  rw [binary_score_integral P A hA v0 v1]
  ring

/-- The limiting two-atom quadratic variation is strictly positive. -/
theorem binary_score_variation_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (v0 v1 : ℝ) (hp0 : 0 < P.real A) (hp1 : P.real A < 1) (hv : v0 ≠ v1) :
    0 < ∫ ω, (binaryScore A v0 v1 ω - ((1 - P.real A) * v0 + P.real A * v1)) ^ 2 ∂P := by
  rw [binary_score_variation P A hA v0 v1]
  apply mul_pos (mul_pos hp0 (sub_pos.mpr hp1))
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hv))

/-- The probability-integral transform is a direct CDF identity. A continuous strictly
increasing normal CDF satisfies these primitive hypotheses. -/
theorem probability_integral_transform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (F : ℝ → ℝ) (hstrict : StrictMono F)
    (honto : ∀ t : ℝ, 0 < t → t < 1 → ∃ x, F x = t)
    (hcdf : ∀ x : ℝ, P.real {ω | Z ω ≤ x} = F x)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    P.real {ω | F (Z ω) ≤ t} = t := by
  obtain ⟨x, hx⟩ := honto t ht0 ht1
  have hs : {ω | F (Z ω) ≤ t} = {ω | Z ω ≤ x} := by
    ext ω
    rw [← hx]
    exact hstrict.le_iff_le
  rw [hs, hcdf, hx]

/-- Conditional selection probabilities that are asymptotic to a continuous CDF
of a Gaussian contrast inherit the probability-integral-transform weak law. -/
theorem bootstrap_probability_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (Z q : ℕ → Ω → ℝ) (Z' : Ω' → ℝ) (F : ℝ → ℝ) (hF : Continuous F)
    (hZ : TendstoInDistribution Z atTop Z' (fun _ => P) P')
    (hrem : TendstoInMeasure P (fun n ω => q n ω - F (Z n ω)) atTop 0)
    (hmeas : ∀ n, AEMeasurable (q n) P) :
    TendstoInDistribution q atTop (fun ω => F (Z' ω)) (fun _ => P) P' := by
  exact sampling_limit_with_remainder P P' (fun n ω => F (Z n ω)) q
    (fun ω => F (Z' ω)) (hZ.continuous_comp hF) hrem hmeas

/-- Ordinary resampling subtracts the observed folded contrast, whereas resampling
from an exactly symmetrized law has zero population contrast. -/
theorem shifted_fold_identity (sign a b a' b' : ℝ) :
    (a + a' + sign * |b + b'|) - (a + sign * |b|) =
      shiftedFold sign a b a' b' := by
  unfold shiftedFold
  ring

theorem symmetrized_fold_identity (sign a a' b' : ℝ) :
    shiftedFold sign a 0 a' b' = a' + sign * |b'| := by
  simp [shiftedFold]

/-- The folded increment depends nontrivially on the observed contrast. This is the
explicit nonsmooth algebra behind the cited general bootstrap failure theorem. -/
theorem shifted_fold_not_constant :
    shiftedFold 1 0 0 0 (-1) ≠ shiftedFold 1 0 1 0 (-1) := by
  norm_num [shiftedFold]

end CoalescentPCA
end
