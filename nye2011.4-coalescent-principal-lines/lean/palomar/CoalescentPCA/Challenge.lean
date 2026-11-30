import Mathlib

noncomputable section
namespace CoalescentPCAChallenge

section Definitions
/-! Definitions for the three-taxon coalescent principal-line calculation.

The density-to-moment calculation and probability limit theorems are separate
mathematical steps. These definitions expose the actual empirical objective and
the explicit moment table used in those steps. No probabilistic oracle or new
foundational assumption is introduced. This is an uncompiled, source-reviewed proof draft. -/


/-- Sub-probability moments of the concordant ray, orders zero through four;
`u = exp (-T)` in the coalescent model. -/
def conMoment (T u : ℝ) : Fin 5 → ℝ :=
  ![1 - 2 * u / 3, T + u / 3, T ^ 2 + 2 - 4 * u / 3,
    T ^ 3 + 6 * T + 2 * u, T ^ 4 + 12 * T ^ 2 + 24 - 16 * u]

/-- Sub-probability moments on either discordant ray. -/
def disMoment (u : ℝ) : Fin 5 → ℝ :=
  ![u / 3, u / 3, 2 * u / 3, 2 * u, 8 * u]

def mscMoment (T u : ℝ) (ray : Fin 3) (k : Fin 5) : ℝ :=
  if ray = 0 then conMoment T u k else disMoment u k

def sampleMean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / (Fintype.card ι : ℝ)

def rayMoment {ι : Type*} [Fintype ι] (J : ι → Fin 3) (R : ι → ℝ)
    (ray : Fin 3) (k : ℕ) : ℝ :=
  sampleMean (fun i => if J i = ray then R i ^ k else 0)

/-- Signed coordinate of the nearest point on the complete two-ray line.
The metric verification is the tripod projection argument in the manuscript. -/
def pairCoordinate (j k ray : Fin 3) (r : ℝ) : ℝ :=
  if ray = j then r else if ray = k then -r else 0

def empiricalProjectionMean {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) : ℝ :=
  sampleMean (fun i => pairCoordinate j k (J i) (R i))

/-- Nye's projected squared distances from a specified anchor coordinate. -/
def empiricalProjectedScore {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (a : ℝ) : ℝ :=
  sampleMean (fun i => (pairCoordinate j k (J i) (R i) - a) ^ 2)

/-- The alternative statistic centered at the projected sample mean. -/
def empiricalProjectedVariance {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) : ℝ :=
  empiricalProjectedScore J R j k (empiricalProjectionMean J R j k)

def pairScore (Sj Sk Mj Mk a : ℝ) : ℝ :=
  Sj + Sk - 2 * a * (Mj - Mk) + a ^ 2

def bestRayZeroScore (S0 S1 S2 M0 M1 M2 a : ℝ) : ℝ :=
  S0 - 2 * a * M0 + a ^ 2 + max (S1 + 2 * a * M1) (S2 + 2 * a * M2)

def bestOriginScore (S0 S1 S2 : ℝ) : ℝ :=
  max (S0 + S1) (max (S0 + S2) (S1 + S2))

def populationPairScore (T u a : ℝ) : ℝ :=
  pairScore (conMoment T u 2) (disMoment u 2)
    (conMoment T u 1) (disMoment u 1) a

def conditionalConcordantMean (T u : ℝ) : ℝ :=
  conMoment T u 1 / conMoment T u 0

def criticalOriginValue (T : ℝ) : ℝ := T ^ 2 + 3 / 2

def criticalMajorityValue (T : ℝ) : ℝ := T ^ 2 + T + 7 / 4

/-- Covariance of the raywise squared-radius observations. Distinct-ray
products vanish; on a diagonal the product is the fourth moment. -/
def secondMomentCovariance (T u : ℝ) (j k : Fin 3) : ℝ :=
  (if j = k then mscMoment T u j 4 else 0) -
    mscMoment T u j 2 * mscMoment T u k 2

def covarianceForm (Σ : Fin 3 → Fin 3 → ℝ) (v w : Fin 3 → ℝ) : ℝ :=
  ∑ j, ∑ k, v j * Σ j k * w k

/-- The literal centered, square-root-normalized vector sum. -/
def normalizedSum {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) (m : E) (n : ℕ) (ω : Ω) : E :=
  (Real.sqrt (n : ℝ))⁻¹ • ((∑ k ∈ Finset.range n, X k ω) - (n : ℝ) • m)

/-- A two-atom statistic driven by a measurable majority event. -/
def binaryScore {Ω : Type*} (A : Set Ω) (v0 v1 : ℝ) : Ω → ℝ := by
  classical
  exact fun ω => if ω ∈ A then v1 else v0

/-- The correct centered bootstrap increment at a nonzero observed contrast. -/
def shiftedFold (sign a b a' b' : ℝ) : ℝ :=
  a' + sign * (|b + b'| - |b|)
end Definitions

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace

theorem pair_coordinate_difference (j k : Fin 3) (hjk : j ≠ k)
    (ray : Fin 3) (r : ℝ) :
    pairCoordinate j k ray r =
      (if ray = j then r else 0) - (if ray = k then r else 0) := by
  sorry

theorem pair_coordinate_square (j k : Fin 3) (hjk : j ≠ k)
    (ray : Fin 3) (r : ℝ) :
    pairCoordinate j k ray r ^ 2 =
      (if ray = j then r ^ 2 else 0) + (if ray = k then r ^ 2 else 0) := by
  sorry

theorem sample_mean_centered_square {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (a : ℝ) :
    sampleMean (fun i => (f i - a) ^ 2) =
      sampleMean (fun i => f i ^ 2) - 2 * a * sampleMean f + a ^ 2 := by
  sorry

theorem empirical_projection_mean_eq {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (hjk : j ≠ k) :
    empiricalProjectionMean J R j k = rayMoment J R j 1 - rayMoment J R k 1 := by
  sorry

theorem empirical_projection_second_eq {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (hjk : j ≠ k) :
    sampleMean (fun i => pairCoordinate j k (J i) (R i) ^ 2) =
      rayMoment J R j 2 + rayMoment J R k 2 := by
  sorry

theorem empirical_projected_score_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (hjk : j ≠ k) (a : ℝ) :
    empiricalProjectedScore J R j k a =
      pairScore (rayMoment J R j 2) (rayMoment J R k 2)
        (rayMoment J R j 1) (rayMoment J R k 1) a := by
  sorry

theorem empirical_centering_identity {ι : Type*} [Fintype ι] [Nonempty ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (a : ℝ) :
    empiricalProjectedVariance J R j k =
      empiricalProjectedScore J R j k a - (empiricalProjectionMean J R j k - a) ^ 2 := by
  sorry

theorem empirical_centered_pair_score_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (hjk : j ≠ k) :
    empiricalProjectedVariance J R j k =
      rayMoment J R j 2 + rayMoment J R k 2 -
        (rayMoment J R j 1 - rayMoment J R k 1) ^ 2 := by
  sorry

theorem fixed_center_remainder (s m T : ℝ) :
    (s - 2 * T * m + T ^ 2) - (s - m ^ 2) = (m - T) ^ 2 := by
  sorry

theorem max_folded_identity (x y : ℝ) :
    max x y = (x + y) / 2 + |x - y| / 2 := by
  sorry

theorem min_folded_identity (x y : ℝ) :
    min x y = (x + y) / 2 - |x - y| / 2 := by
  sorry

theorem ray_zero_score_is_maximum (S0 S1 S2 M0 M1 M2 a : ℝ) :
    bestRayZeroScore S0 S1 S2 M0 M1 M2 a =
      max (pairScore S0 S1 M0 M1 a) (pairScore S0 S2 M0 M2 a) := by
  sorry

theorem ray_zero_score_folded (S0 S1 S2 M0 M1 M2 a : ℝ) :
    bestRayZeroScore S0 S1 S2 M0 M1 M2 a =
      S0 - 2 * a * M0 + a ^ 2 + (S1 + S2) / 2 + a * (M1 + M2) +
        |(S1 - S2) / 2 + a * (M1 - M2)| := by
  sorry

theorem origin_score_complement (S0 S1 S2 : ℝ) :
    bestOriginScore S0 S1 S2 = S0 + S1 + S2 - min S0 (min S1 S2) := by
  sorry

theorem origin_score_when_concordant_largest (S0 S1 S2 : ℝ)
    (h1 : S1 ≤ S0) (h2 : S2 ≤ S0) :
    bestOriginScore S0 S1 S2 = S0 + max S1 S2 := by
  sorry

theorem residual_minimum_when_concordant_largest (S0 S1 S2 : ℝ)
    (h1 : S1 ≤ S0) : min S0 (min S1 S2) = min S1 S2 := by
  sorry

theorem moment_mass_one (T u : ℝ) : conMoment T u 0 + 2 * disMoment u 0 = 1 := by
  sorry

theorem moment_first_difference (T u : ℝ) :
    conMoment T u 1 - disMoment u 1 = T := by
  sorry

theorem moment_total_second (T u : ℝ) :
    conMoment T u 2 + 2 * disMoment u 2 = T ^ 2 + 2 := by
  sorry

theorem concordant_second_gap (T u : ℝ) :
    conMoment T u 2 - disMoment u 2 = T ^ 2 + 2 - 2 * u := by
  sorry

theorem concordant_second_strict (T u : ℝ) (hT : 0 < T) (hu : u ≤ 1) :
    disMoment u 2 < conMoment T u 2 := by
  sorry

theorem majority_threshold (T u : ℝ) :
    (1 / 2 : ℝ) < conMoment T u 0 ↔ u < 3 / 4 := by
  sorry

theorem population_pair_score_polynomial (T u a : ℝ) :
    populationPairScore T u a = T ^ 2 + 2 - 2 * u / 3 - 2 * a * T + a ^ 2 := by
  sorry

theorem critical_concordant_probability (T : ℝ) :
    conMoment T (3 / 4) 0 = 1 / 2 := by
  sorry

theorem critical_conditional_mean (T : ℝ) :
    conditionalConcordantMean T (3 / 4) = 2 * T + 1 / 2 := by
  sorry

theorem critical_origin_score (T : ℝ) :
    populationPairScore T (3 / 4) 0 = criticalOriginValue T := by
  sorry

theorem critical_majority_score (T : ℝ) :
    populationPairScore T (3 / 4) (conditionalConcordantMean T (3 / 4)) =
      criticalMajorityValue T := by
  sorry

theorem critical_score_jump (T : ℝ) :
    criticalMajorityValue T - criticalOriginValue T = T + 1 / 4 := by
  sorry

theorem critical_score_jump_positive (T : ℝ) (hT : 0 ≤ T) :
    criticalOriginValue T < criticalMajorityValue T := by
  sorry

theorem frechet_anchor_score (T u : ℝ) :
    populationPairScore T u (T - u / 3) = 2 - 2 * u / 3 + u ^ 2 / 9 := by
  sorry

theorem critical_frechet_score (T : ℝ) :
    populationPairScore T (3 / 4) (T - 1 / 4) = 25 / 16 := by
  sorry

theorem centered_population_score (T u : ℝ) :
    conMoment T u 2 + disMoment u 2 -
      (conMoment T u 1 - disMoment u 1) ^ 2 = 2 - 2 * u / 3 := by
  sorry

theorem centered_population_preference (T u : ℝ) (hu : u < 1) :
    2 * disMoment u 2 < conMoment T u 2 + disMoment u 2 -
      (conMoment T u 1 - disMoment u 1) ^ 2 := by
  sorry

theorem critical_centered_score (T : ℝ) :
    conMoment T (3 / 4) 2 + disMoment (3 / 4) 2 -
      (conMoment T (3 / 4) 1 - disMoment (3 / 4) 1) ^ 2 = 3 / 2 := by
  sorry

theorem discordant_average_difference_covariance (T u : ℝ) :
    covarianceForm (secondMomentCovariance T u)
      ![0, 1 / 2, 1 / 2] ![0, 1 / 2, -(1 / 2)] = 0 := by
  sorry

theorem discordant_average_variance (T u : ℝ) :
    covarianceForm (secondMomentCovariance T u)
      ![0, 1 / 2, 1 / 2] ![0, 1 / 2, 1 / 2] = 4 * u - 4 * u ^ 2 / 9 := by
  sorry

theorem discordant_half_difference_variance (T u : ℝ) :
    covarianceForm (secondMomentCovariance T u)
      ![0, 1 / 2, -(1 / 2)] ![0, 1 / 2, -(1 / 2)] = 4 * u := by
  sorry

theorem root_score_average_variance (T u : ℝ) :
    covarianceForm (secondMomentCovariance T u)
      ![1, 1 / 2, 1 / 2] ![1, 1 / 2, 1 / 2] =
      T ^ 4 + 12 * T ^ 2 + 24 - 12 * u - (T ^ 2 + 2 - 2 * u / 3) ^ 2 := by
  sorry

theorem root_score_average_difference_covariance (T u : ℝ) :
    covarianceForm (secondMomentCovariance T u)
      ![1, 1 / 2, 1 / 2] ![0, 1 / 2, -(1 / 2)] = 0 := by
  sorry

theorem anchored_discordant_half_difference_variance (u a : ℝ) :
    2 * (disMoment u 4 / 4 + a * disMoment u 3 + a ^ 2 * disMoment u 2) =
      4 * u * (1 + a + a ^ 2 / 3) := by
  sorry

theorem centered_symmetric_variance (T u : ℝ) :
    conMoment T u 4 - 4 * T * conMoment T u 3 + 4 * T ^ 2 * conMoment T u 2 +
      2 * (disMoment u 4 / 4 + T * disMoment u 3 + T ^ 2 * disMoment u 2) -
      (populationPairScore T u T - T ^ 2) ^ 2 =
      20 - 28 * u / 3 - 4 * T * u - 16 * T ^ 2 * u / 3 - 4 * u ^ 2 / 9 := by
  sorry

theorem conditional_mean_equation (T u : ℝ) (hp : conMoment T u 0 ≠ 0) :
    conditionalConcordantMean T u * conMoment T u 0 = conMoment T u 1 := by
  sorry

theorem star_covariance_entries (j k : Fin 3) :
    secondMomentCovariance 0 1 j k = if j = k then 68 / 9 else -(4 / 9) := by
  sorry

theorem star_covariance_decomposition (j k : Fin 3) :
    secondMomentCovariance 0 1 j k =
      20 / 9 + 8 * ((if j = k then 1 else 0) - (1 / 3 : ℝ)) := by
  sorry

theorem minimum_common_shift (a x y z : ℝ) :
    min (a + x) (min (a + y) (a + z)) = a + min x (min y z) := by
  sorry

theorem star_score_decomposition (a x y z : ℝ) (h : x + y + z = 0) :
    bestOriginScore (a + x) (a + y) (a + z) = 2 * a - min x (min y z) := by
  sorry

theorem nonnegative_affine_velocity_eq_zero (b v : ℝ)
    (h : ∀ t : ℝ, 0 ≤ b + t * v) : v = 0 := by
  sorry

theorem coalescent_exp_bounds (T : ℝ) (hT : 0 ≤ T) :
    0 < Real.exp (-T) ∧ Real.exp (-T) ≤ 1 := by
  sorry

theorem critical_exponential : Real.exp (-Real.log (4 / 3 : ℝ)) = 3 / 4 := by
  sorry

theorem coalescent_majority_threshold (T : ℝ) :
    (1 / 2 : ℝ) < conMoment T (Real.exp (-T)) 0 ↔ Real.log (4 / 3 : ℝ) < T := by
  sorry

theorem coalescent_concordant_preference (T : ℝ) (hT : 0 < T) :
    disMoment (Real.exp (-T)) 2 < conMoment T (Real.exp (-T)) 2 := by
  sorry

theorem actual_critical_jump_positive :
    criticalOriginValue (Real.log (4 / 3 : ℝ)) <
      criticalMajorityValue (Real.log (4 / 3 : ℝ)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem sampling_limit_with_remainder {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X V : ℕ → Ω → ℝ) (Y : Ω' → ℝ)
    (hlimit : TendstoInDistribution X atTop Y (fun _ => P) P')
    (hrem : TendstoInMeasure P (V - X) atTop 0)
    (hmeas : ∀ n, AEMeasurable (V n) P) :
    TendstoInDistribution V atTop Y (fun _ => P) P' := by
  sorry

theorem binary_score_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (v0 v1 : ℝ) (f : ℝ → ℝ) :
    (∫ ω, f (binaryScore A v0 v1 ω) ∂P) =
      (1 - P.real A) * f v0 + P.real A * f v1 := by
  sorry

theorem binary_score_weak_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (A : ℕ → Set Ω) (A' : Set Ω') (v0 v1 : ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hA' : MeasurableSet A')
    (hprob : Tendsto (fun n => P.real (A n)) atTop (𝓝 (P'.real A'))) :
    TendstoInDistribution (fun n => binaryScore (A n) v0 v1) atTop
      (binaryScore A' v0 v1) (fun _ => P) P' := by
  sorry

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
  sorry

theorem binary_score_variation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (v0 v1 : ℝ) :
    (∫ ω, (binaryScore A v0 v1 ω - ((1 - P.real A) * v0 + P.real A * v1)) ^ 2 ∂P) =
      P.real A * (1 - P.real A) * (v1 - v0) ^ 2 := by
  sorry

theorem binary_score_variation_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (v0 v1 : ℝ) (hp0 : 0 < P.real A) (hp1 : P.real A < 1) (hv : v0 ≠ v1) :
    0 < ∫ ω, (binaryScore A v0 v1 ω - ((1 - P.real A) * v0 + P.real A * v1)) ^ 2 ∂P := by
  sorry

theorem probability_integral_transform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (F : ℝ → ℝ) (hstrict : StrictMono F)
    (honto : ∀ t : ℝ, 0 < t → t < 1 → ∃ x, F x = t)
    (hcdf : ∀ x : ℝ, P.real {ω | Z ω ≤ x} = F x)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    P.real {ω | F (Z ω) ≤ t} = t := by
  sorry

theorem bootstrap_probability_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (Z q : ℕ → Ω → ℝ) (Z' : Ω' → ℝ) (F : ℝ → ℝ) (hF : Continuous F)
    (hZ : TendstoInDistribution Z atTop Z' (fun _ => P) P')
    (hrem : TendstoInMeasure P (fun n ω => q n ω - F (Z n ω)) atTop 0)
    (hmeas : ∀ n, AEMeasurable (q n) P) :
    TendstoInDistribution q atTop (fun ω => F (Z' ω)) (fun _ => P) P' := by
  sorry

theorem shifted_fold_identity (sign a b a' b' : ℝ) :
    (a + a' + sign * |b + b'|) - (a + sign * |b|) =
      shiftedFold sign a b a' b' := by
  sorry

theorem symmetrized_fold_identity (sign a a' b' : ℝ) :
    shiftedFold sign a 0 a' b' = a' + sign * |b'| := by
  sorry

theorem shifted_fold_not_constant :
    shiftedFold 1 0 0 0 (-1) ≠ shiftedFold 1 0 1 0 (-1) := by
  sorry

end CoalescentPCAChallenge
