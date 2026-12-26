import CoalescentPCA.SamplingDefs
import CoalescentPCA.Algebra

noncomputable section
namespace CoalescentPCA
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace

private theorem normalizedSum_ae {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → E) (m : E) (hXm : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    AEMeasurable (normalizedSum X m n) P := by
  have hsum := (Finset.range n).aemeasurable_fun_sum (fun i _ => hXm i)
  exact (hsum.sub (aemeasurable_const (b := (n : ℝ) • m))).const_smul
    (Real.sqrt (n : ℝ))⁻¹

private theorem inner_iid {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → E)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (t : E) :
    iIndepFun (fun i ω => ⟪X i ω, t⟫) P ∧
      ∀ i, IdentDistrib (fun ω => ⟪X i ω, t⟫) (fun ω => ⟪X 0 ω, t⟫) P P := by
  have hm : Measurable (fun x : E => ⟪x, t⟫) := by fun_prop
  exact ⟨hindep.comp (fun _ x => ⟪x, t⟫) (fun _ => hm), fun i => (hident i).comp hm⟩

private theorem inner_normalizedSum {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → Ω → E) (m t : E) :
    (fun n ω => ⟪normalizedSum X m n ω, t⟫) =
      fun (n : ℕ) (ω : Ω) => (Real.sqrt (n : ℝ))⁻¹ *
        ((∑ k ∈ Finset.range n, ⟪X k ω, t⟫) - n * ⟪m, t⟫) := by
  funext n ω
  simp only [normalizedSum, real_inner_smul_left, inner_sub_left, sum_inner]

set_option maxHeartbeats 350000 in
/-- Cramér–Wold reduces the vector central limit theorem to the scalar limit
for each projection with the prescribed Gaussian variance. -/
theorem iid_vector_clt {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (m : E) (Y : Ω' → E)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : AEMeasurable Y P')
    (hL2 : ∀ t : E, MemLp (fun ω => ⟪X 0 ω, t⟫) 2 P)
    (hmean : ∀ t : E, (∫ ω, ⟪X 0 ω, t⟫ ∂P) = ⟪m, t⟫)
    (hgauss : ∀ t : E, HasLaw (fun ω => ⟪Y ω, t⟫)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω, t⟫; P]).toNNReal) P') :
    TendstoInDistribution (normalizedSum X m) atTop Y (fun _ => P) P' := by
  have hXm (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  apply TendstoInDistribution.of_inner hY (normalizedSum_ae P X m hXm)
  intro t
  obtain ⟨hi, he⟩ := inner_iid P X hindep hident t
  rw [inner_normalizedSum, ← hmean t]
  exact tendstoInDistribution_inv_sqrt_mul_sum_sub (hgauss t) (hL2 t) hi he

/-- The folded weak limit follows from the vector CLT and continuous mapping. -/
theorem iid_folded_clt {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (m : E) (Y : Ω' → E) (A B : E →L[ℝ] ℝ) (sign : ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : AEMeasurable Y P')
    (hL2 : ∀ t : E, MemLp (fun ω => ⟪X 0 ω, t⟫) 2 P)
    (hmean : ∀ t : E, (∫ ω, ⟪X 0 ω, t⟫ ∂P) = ⟪m, t⟫)
    (hgauss : ∀ t : E, HasLaw (fun ω => ⟪Y ω, t⟫)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω, t⟫; P]).toNNReal) P') :
    TendstoInDistribution
      (fun n ω => A (normalizedSum X m n ω) + sign * |B (normalizedSum X m n ω)|)
      atTop (fun ω => A (Y ω) + sign * |B (Y ω)|) (fun _ => P) P' := by
  exact (iid_vector_clt P P' X m Y hindep hident hY hL2 hmean hgauss).continuous_comp
    (g := fun z => A z + sign * |B z|) (by fun_prop)

/-- Joint star limit for the residual and parallel scores. -/
theorem iid_threeway_clt {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (m : E) (Y : Ω' → E) (A B C : E →L[ℝ] ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : AEMeasurable Y P')
    (hL2 : ∀ t : E, MemLp (fun ω => ⟪X 0 ω, t⟫) 2 P)
    (hmean : ∀ t : E, (∫ ω, ⟪X 0 ω, t⟫ ∂P) = ⟪m, t⟫)
    (hgauss : ∀ t : E, HasLaw (fun ω => ⟪Y ω, t⟫)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω, t⟫; P]).toNNReal) P') :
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

/-- Evaluating a two-atom random variable is a measure identity. -/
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

/-- A convergent majority probability produces the two-atom weak limit.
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
  rw [binary_score_integral P A hA v0 v1
    (fun x => (x - ((1 - P.real A) * v0 + P.real A * v1)) ^ 2)]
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
      shiftedFold sign b a' b' := by
  unfold shiftedFold
  ring

theorem symmetrized_fold_identity (sign a' b' : ℝ) :
    shiftedFold sign 0 a' b' = a' + sign * |b'| := by
  simp [shiftedFold]

/-- The folded increment depends nontrivially on the observed contrast. This is the
explicit nonsmooth algebra behind the cited general bootstrap failure theorem. -/
theorem shifted_fold_not_constant :
    shiftedFold 1 0 0 (-1) ≠ shiftedFold 1 1 0 (-1) := by
  norm_num [shiftedFold]

theorem frequency_tails {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (p ε : ℝ) (n : ℕ)
    (hn : 0 < n) (he : 0 ≤ ε) (hi : iIndepFun X P)
    (hm : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ i, (∫ ω, X i ω ∂P) = p) :
    P.real {ω | p + ε ≤ (∑ i ∈ Finset.range n, X i ω) / n} ≤
        Real.exp (-2 * n * ε^2) ∧
    P.real {ω | (∑ i ∈ Finset.range n, X i ω) / n ≤ p - ε} ≤
        Real.exp (-2 * n * ε^2) := by
  let Y := fun i ω => X i ω - p
  have hind : iIndepFun Y P :=
    hi.comp (fun _ t => t - p) (fun _ => by fun_prop)
  have hneg : iIndepFun (fun i => -Y i) P :=
    hind.comp (fun _ t => -t) (fun _ => by fun_prop)
  have hg (i : ℕ) : HasSubgaussianMGF (Y i) (1 / 4) P := by
    have h := hasSubgaussianMGF_of_mem_Icc (hm i) (hb i)
    rw [hx i] at h
    norm_num at h
    exact h
  have hnn : (0 : ℝ) < n := by exact_mod_cast hn
  have he' : 0 ≤ n * ε := mul_nonneg hnn.le he
  have hp := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind
    (n := n) (fun i _ => hg i) he'
  have hl := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hneg
    (n := n) (fun i _ => (hg i).neg) he'
  have hd : -(n * ε)^2 / (2 * n * ((1 : ℝ) / 4)) = -2 * n * ε^2 := by
    field_simp
    ring
  push_cast at hp hl
  rw [hd] at hp hl
  constructor
  · refine le_trans (measureReal_mono ?_) hp
    intro ω hh
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hh ⊢
    linarith [(le_div_iff₀ hnn).mp hh]
  · refine le_trans (measureReal_mono ?_) hl
    intro ω hh
    simp only [Set.mem_ofPred_eq, Y, Pi.neg_apply, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh ⊢
    linarith [(div_le_iff₀ hnn).mp hh]

theorem largest_frequency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin 3 → ℕ → Ω → ℝ) (p : Fin 3 → ℝ)
    (ε : ℝ) (n : ℕ) (hn : 0 < n) (he : 0 ≤ ε)
    (hi : ∀ j, iIndepFun (X j) P)
    (hm : ∀ j i, AEMeasurable (X j i) P)
    (hb : ∀ j i, ∀ᵐ ω ∂P, X j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ j i, (∫ ω, X j i ω ∂P) = p j)
    (a : Fin 3) (ha : ∀ j, p j ≤ p a) :
    P.real {ω | ε ≤ |max ((∑ i ∈ Finset.range n, X 0 i ω) / n)
      (max ((∑ i ∈ Finset.range n, X 1 i ω) / n)
        ((∑ i ∈ Finset.range n, X 2 i ω) / n)) - p a|} ≤
        4 * Real.exp (-2 * n * ε^2) := by
  let f := fun j ω => (∑ i ∈ Finset.range n, X j i ω) / n
  let U := fun j => {ω | p j + ε ≤ f j ω}
  let L := {ω | f a ω ≤ p a - ε}
  have ht (j : Fin 3) :=
    frequency_tails P (X j) (p j) ε n hn he (hi j) (hm j) (hb j) (hx j)
  have hU : P.real (⋃ j, U j) ≤ 3 * Real.exp (-2 * n * ε^2) := by
    refine (measureReal_iUnion_fintype_le U).trans ?_
    calc
      _ ≤ ∑ _j : Fin 3, Real.exp (-2 * n * ε^2) :=
        Finset.sum_le_sum fun j _ => (ht j).1
      _ = _ := by simp
  refine le_trans (measureReal_mono (s₂ := (⋃ j, U j) ∪ L) ?_) ?_
  · intro ω hw
    change ε ≤ |max (f 0 ω) (max (f 1 ω) (f 2 ω)) - p a| at hw
    by_contra hn'
    have hu (j : Fin 3) : f j ω < p a + ε := by
      apply lt_of_lt_of_le _ (add_le_add_left (ha j) ε)
      exact lt_of_not_ge fun h => hn' (Or.inl (Set.mem_iUnion.mpr ⟨j,h⟩))
    have hl : p a - ε < f a ω := lt_of_not_ge fun h => hn' (Or.inr h)
    have hl' : f a ω ≤ max (f 0 ω) (max (f 1 ω) (f 2 ω)) := by
      fin_cases a <;> simp
    have hu' := max_lt (hu 0) (max_lt (hu 1) (hu 2))
    exact (not_lt_of_ge hw) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · have hl : P.real L ≤ Real.exp (-2 * n * ε^2) := (ht a).2
    exact (measureReal_union_le _ _).trans (by linarith)

theorem score_frequency_identity (T u : ℝ) :
    conMoment T u 2 + disMoment u 2 -
      (conMoment T u 1 - disMoment u 1)^2 = 1 + conMoment T u 0 ∧
    disMoment u 2 = 1 - conMoment T u 0 := by
  rw [centered_population_score]
  norm_num [conMoment, disMoment]
  ring

theorem local_star_scores (s d x y z : ℝ) :
    min (s+d+x) (min (s+y) (s+z)) - s = min (d+x) (min y z) ∧
    bestOriginScore (s+d+x) (s+y) (s+z) - (2*s+d) =
      x+y+z - min (d+x) (min y z) := by
  rw [origin_score_complement, add_assoc s d x, minimum_common_shift]
  constructor <;> ring

theorem local_star_order (d x y z : ℝ) (hd : 0 < d) :
    min x (min y z) ≤ min (d+x) (min y z) ∧
    (min x (min y z) < min (d+x) (min y z) ↔ x < min y z) := by
  have h : x < d+x := by linarith
  constructor
  · exact min_le_min h.le le_rfl
  · constructor
    · intro hh
      by_contra! hn
      rw [min_eq_right hn] at hh
      exact (not_lt_of_ge (min_le_right _ _)) hh
    · intro hh
      rw [min_eq_left hh.le]
      exact lt_min h hh

theorem local_star_limit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ℕ → Measure Ω) (P' : Measure Ω') [∀ n, IsProbabilityMeasure (P n)]
    [IsProbabilityMeasure P'] (X : ℕ → Ω → ℝ × ℝ × ℝ × ℝ) (Y : Ω' → ℝ × ℝ × ℝ × ℝ)
    (hl : TendstoInDistribution X atTop Y P P') :
    TendstoInDistribution
      (fun n ω => let z := X n ω
                  let m := min (z.1+z.2.1) (min z.2.2.1 z.2.2.2)
                  (m,z.2.1+z.2.2.1+z.2.2.2-m))
      atTop
      (fun ω => let z := Y ω
                let m := min (z.1+z.2.1) (min z.2.2.1 z.2.2.2)
                (m,z.2.1+z.2.2.1+z.2.2.2-m)) P P' := by
  exact hl.continuous_comp (g := fun z =>
      (min (z.1+z.2.1) (min z.2.2.1 z.2.2.2),
       z.2.1+z.2.2.1+z.2.2.2-min (z.1+z.2.1) (min z.2.2.1 z.2.2.2))) (by fun_prop)

theorem exponential_comparison (A B C q : ℝ) (hb : 0 ≤ B) (ha : 3*B ≤ A)
    (hq : 1 ≤ q) (hl : A/q ≤ C) (hu : C ≤ q*A) :
    (A-B)/q ≤ C-B/q ∧ C-B/q ≤ q^2*(A-B) := by
  constructor
  · rw [sub_div]
    exact sub_le_sub_right hl _
  · have h := mul_nonneg (show 0 ≤ q^2*(q-1) by
      exact mul_nonneg (sq_nonneg _) (by linarith)) (sub_nonneg.mpr ha)
    have he := mul_nonneg (mul_nonneg (sq_nonneg (q-1))
      (show 0 ≤ 2*q+1 by linarith)) hb
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < q)]
    nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ q by linarith)]

theorem concordant_density_ratio (T r δ : ℝ) (ht : 0 ≤ T) (hr : 0 ≤ r) (hd : 0 ≤ δ) :
    let f := fun t : ℝ => Real.exp (-|r-t|)/2 - Real.exp (-r-t)/6
    0 < f T ∧ f T / Real.exp δ ≤ f (T+δ) ∧ f (T+δ) ≤ (Real.exp δ)^2 * f T := by
  have hA : Real.exp (-r-T) ≤ Real.exp (-|r-T|) := by
    rw [Real.exp_le_exp]
    linarith [abs_le.mpr (show -(r+T) ≤ r-T ∧ r-T ≤ r+T by constructor <;> linarith)]
  have low : |r-(T+δ)| ≤ |r-T|+δ := by
    rw [← sub_sub]
    simpa only [abs_of_nonneg hd] using abs_sub (r-T) δ
  have high : |r-T| ≤ |r-(T+δ)|+δ := by
    simpa only [abs_of_nonneg hd, show r-(T+δ)+δ = r-T by ring] using
      abs_add_le (r-(T+δ)) δ
  have hi : Real.exp δ ≥ 1 := Real.one_le_exp_iff.mpr hd
  have hlo : Real.exp (-|r-T|)/2 / Real.exp δ ≤ Real.exp (-|r-(T+δ)|)/2 := by
    rw [div_right_comm, ← Real.exp_sub]
    gcongr
    linarith
  have hup : Real.exp (-|r-(T+δ)|)/2 ≤ Real.exp δ * (Real.exp (-|r-T|)/2) := by
    rw [← mul_div_assoc, ← Real.exp_add]
    gcongr
    linarith
  dsimp
  constructor
  · linarith [Real.exp_pos (-r-T)]
  · rw [← sub_sub (-r) T δ, Real.exp_sub (-r-T) δ, div_right_comm (Real.exp (-r-T)) (Real.exp δ)]
    exact exponential_comparison _ _ _ _ (by positivity) (by linarith) hi hlo hup

theorem discordant_density_ratio (T r δ : ℝ) :
    Real.exp (-r-(T+δ))/3 = (Real.exp (-r-T)/3) / Real.exp δ := by
  rw [← sub_sub, Real.exp_sub, div_right_comm]

theorem no_separating_events (p q : ℕ → ℝ) (b : ℝ)
    (bound : ∀ᶠ n in atTop, (q n)^2 ≤ b * p n)
    (hp : Tendsto p atTop (𝓝 0)) : ¬Tendsto q atTop (𝓝 1) := by
  intro hq
  have h := le_of_tendsto_of_tendsto (hq.pow 2) (hp.const_mul b) bound
  norm_num at h

theorem label_confidence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ℕ → Ω → Fin 3) (p : Fin 3 → ℝ)
    (ε : ℝ) (n : ℕ) (hn : 0 < n) (he : 0 ≤ ε)
    (hi : iIndepFun J P) (hm : ∀ i, Measurable (J i))
    (hp : ∀ j i, P.real {ω | J i ω = j} = p j)
    (a : Fin 3) (ha : ∀ j, p j ≤ p a) :
    let f := fun (j : Fin 3) ω =>
      (∑ i ∈ Finset.range n, if J i ω = j then (1 : ℝ) else 0) / n
    P.real {ω | ε ≤ |max (f 0 ω) (max (f 1 ω) (f 2 ω)) - p a|} ≤
        4 * Real.exp (-2 * n * ε^2) := by
  let X := fun (j : Fin 3) i ω => if J i ω = j then (1 : ℝ) else 0
  have hme (j : Fin 3) (i : ℕ) : MeasurableSet {ω | J i ω = j} :=
    measurableSet_eq_fun (hm i) measurable_const
  refine largest_frequency P X p ε n hn he ?_ ?_ ?_ ?_ a ha
  · exact fun j => hi.comp (fun _ t => if t = j then (1 : ℝ) else 0)
      (fun _ => measurable_of_finite _)
  · exact fun j i => (Measurable.ite (hme j i) measurable_const measurable_const).aemeasurable
  · intro j i
    filter_upwards with ω
    simp only [X]
    split <;> simp
  · intro j i
    have hfun : X j i = Set.indicator {ω | J i ω = j} (fun _ => (1 : ℝ)) := by
      ext ω
      simp [X, Set.indicator]
    rw [hfun, integral_indicator (hme j i), setIntegral_const, hp, smul_eq_mul, mul_one]

theorem local_second_moment (δ h m : ℝ) (n : ℕ) (hd : 0 ≤ δ) (hs : δ ≤ 1/4)
    (hm : 0 ≤ m) (hb : m ≤ 1 + (Real.exp (2*δ)-1)^2)
    (hn : n * δ^2 ≤ h^2) : m^n ≤ Real.exp (16*h^2) := by
  have hx : Real.exp (2*δ) - 1 ≤ 4*δ := by
    have he := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ 2*δ by linarith)
      (by linarith)
    have h1 : 1/(1-2*δ) ≤ 1+4*δ := (div_le_iff₀ (by linarith)).mpr
      (by nlinarith [mul_nonneg hd (sub_nonneg.mpr hs)])
    linarith
  have h0 : 0 ≤ Real.exp (2*δ)-1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))
  have hle : m ≤ Real.exp (16*δ^2) := by
    nlinarith [pow_le_pow_left₀ h0 hx 2, Real.add_one_le_exp (16*δ^2)]
  refine le_trans (pow_le_pow_left₀ hm hle n) ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  linarith

theorem bounded_likelihood_second {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Ω → ℝ) (b : ℝ)
    (hm : Integrable L P) (hm2 : Integrable (fun x => L x ^ 2) P)
    (he : (∫ x, L x ∂P) = 1) (hb : ∀ᵐ x ∂P, |L x - 1| ≤ b) :
    (∫ x, L x ^ 2 ∂P) ≤ 1 + b^2 := by
  have h := integral_mono_ae (hm2.sub ((hm.const_mul 2).sub (integrable_const 1)))
    (integrable_const (μ := P) (b^2)) (by
      filter_upwards [hb] with x hx
      simp only [Pi.sub_apply]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hx 2, sq_abs (L x - 1)])
  rw [integral_sub' hm2 ((hm.const_mul 2).sub (integrable_const 1)),
      integral_sub' (hm.const_mul 2) (integrable_const 1), integral_const_mul, he] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  linarith

theorem testing_floor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Ω → ℝ) (b : ℝ) (A : Set Ω)
    (hm : Integrable L P) (hm2 : Integrable (fun x => L x ^ 2) P)
    (ha : MeasurableSet A) (hb : 1 ≤ b) (he : (∫ x, L x ^ 2 ∂P) ≤ b)
    (hq : (∫ x in A, L x ∂P) ≤ 1) :
    1/(4*b) ≤ P.real A + (1 - ∫ x in A, L x ∂P) := by
  have h := integral_mono_ae ((hm.const_mul (4*b)).indicator ha)
    (hm2.add ((integrable_const (4*b^2)).indicator ha)) (by
      filter_upwards with x
      simp only [Set.indicator, Pi.add_apply]
      split
      · nlinarith [sq_nonneg (L x - 2*b)]
      · nlinarith [sq_nonneg (L x)])
  rw [integral_indicator ha, integral_const_mul, integral_add' hm2
    ((integrable_const _).indicator ha), integral_indicator ha,
    setIntegral_const, smul_eq_mul] at h
  have hb' : 0 < b := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 4*b)]
  apply le_of_mul_le_mul_left _ hb'
  nlinarith [mul_nonneg (show 0 ≤ b*b-b by nlinarith) (sub_nonneg.mpr hq)]

end CoalescentPCA
end
