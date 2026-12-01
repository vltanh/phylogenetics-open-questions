import KingmanMixture.Algebra

namespace KingmanMixture

open MeasureTheory

private theorem integral_add_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ ω, (f ω + g ω) + h ω ∂μ) =
      ((∫ ω, f ω ∂μ) + (∫ ω, g ω ∂μ)) + (∫ ω, h ω ∂μ) := by
  calc
    _ = (∫ ω, f ω + g ω ∂μ) + (∫ ω, h ω ∂μ) := by
      simpa only [Pi.add_apply] using integral_add (hf.add hg) hh
    _ = _ := by rw [integral_add hf hg]

/-- The finite-list coalescent construction, with explicit waiting-time moment hypotheses,
has the raw moments computed by the algebraic recursion. -/
theorem raw_moments_realized {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ) (h : WaitingMomentConditions μ W) (k : ℕ) :
    (∫ ω, totalAge W k ω ∂μ) = (kingmanRaw k).total ∧
    (∫ ω, (totalAge W k ω) ^ 2 ∂μ) = (kingmanRaw k).totalSq ∧
    (∫ ω, squaredAgeSum W k ω ∂μ) = (kingmanRaw k).squareSum := by
  induction k with
  | zero =>
      simpa [totalAge, squaredAgeSum, nodeAges, ageSum, ageSquareSum, kingmanRaw] using
        And.intro h.initial_mean (And.intro h.initial_second h.initial_second)
  | succ k ih =>
      let m : ℝ := (k : ℝ) + 2
      have htotalFun : (fun ω => totalAge W (k + 1) ω) =
          (fun ω => totalAge W k ω + m * W (k + 1) ω) := by
        funext ω
        exact totalAge_succ W k ω
      have htotalSqFun : (fun ω => (totalAge W (k + 1) ω) ^ 2) =
          (fun ω => ((totalAge W k ω) ^ 2 +
            (2 * m) * (W (k + 1) ω * totalAge W k ω)) +
              m ^ 2 * (W (k + 1) ω) ^ 2) := by
        funext ω
        rw [totalAge_succ]
        dsimp [m]
        ring
      have hsquareSumFun : (fun ω => squaredAgeSum W (k + 1) ω) =
          (fun ω => (squaredAgeSum W k ω +
            2 * (W (k + 1) ω * totalAge W k ω)) +
              m * (W (k + 1) ω) ^ 2) := by
        funext ω
        rw [squaredAgeSum_succ]
        dsimp [m]
        ring
      constructor
      · rw [htotalFun, integral_add (h.total_integrable k)
            ((h.wait_integrable (k + 1)).const_mul m), integral_const_mul,
            ih.1, h.wait_mean]
        rfl
      constructor
      · rw [htotalSqFun,
            integral_add_three (h.totalSq_integrable k)
              ((h.cross_integrable k).const_mul (2 * m))
              ((h.waitSq_integrable (k + 1)).const_mul (m ^ 2)),
            integral_const_mul, integral_const_mul,
            h.cross_moment, h.wait_second, ih.1, ih.2.1]
        simp only [kingmanRaw, extendRaw]
        dsimp [m]
        ring
      · rw [hsquareSumFun,
            integral_add_three (h.squareSum_integrable k)
              ((h.cross_integrable k).const_mul 2)
              ((h.waitSq_integrable (k + 1)).const_mul m),
            integral_const_mul, integral_const_mul,
            h.cross_moment, h.wait_second, ih.1, ih.2.2]
        simp only [kingmanRaw, extendRaw]
        dsimp [m]
        ring

/-- Exact first and cross moments of sampling one node and two distinct nodes. -/
theorem sampled_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ) (h : WaitingMomentConditions μ W) (k : ℕ) :
    (∫ ω, meanStatistic W (k + 1) ω ∂μ) = nodeMean (k + 1) ∧
    (∫ ω, pairStatistic W (k + 1) ω ∂μ) = nodePair (k + 1) := by
  have hr := raw_moments_realized μ W h (k + 1)
  have ha := raw_moment_identities (k + 1)
  have hd : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd' : (k : ℝ) + 2 ≠ 0 := by positivity
  constructor
  · simp only [meanStatistic, integral_div]
    rw [hr.1, ha.1]
    norm_num only [Nat.cast_add, Nat.cast_one, add_assoc]
    field_simp [hd, hd']
  · simp only [pairStatistic, integral_div]
    rw [integral_sub (h.totalSq_integrable (k + 1))
          (h.squareSum_integrable (k + 1)), hr.2.1, hr.2.2, ha.2]
    norm_num only [Nat.cast_add, Nat.cast_one, add_assoc]
    field_simp [hd, hd']

/-- The Kingman moment class has strictly negative pair covariance for every n≥3. -/
theorem sampled_pair_covariance_negative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ) (h : WaitingMomentConditions μ W) (k : ℕ) :
    (∫ ω, pairStatistic W (k + 1) ω ∂μ) -
      (∫ ω, meanStatistic W (k + 1) ω ∂μ) ^ 2 < 0 := by
  rw [(sampled_moments μ W h k).1, (sampled_moments μ W h k).2]
  exact nodeCov_strictly_negative k

/-- A probability-space mixing mean always has a nonnegative mean-square deficit.
This allows an arbitrary measurable mixing space, including continuous stem ages. -/
theorem mixing_mean_square_nonnegative {Λ : Type*} [MeasurableSpace Λ]
    (ν : Measure Λ) [IsProbabilityMeasure ν] (f : Λ → ℝ)
    (hf : Integrable f ν) (hf2 : Integrable (fun t => (f t) ^ 2) ν) :
    (∫ t, f t ∂ν) ^ 2 ≤ (∫ t, (f t) ^ 2 ∂ν) := by
  let a : ℝ := ∫ t, f t ∂ν
  have hp : 0 ≤ ∫ t, (f t - a) ^ 2 ∂ν :=
    integral_nonneg (fun t => sq_nonneg (f t - a))
  have heq : (fun t => (f t - a) ^ 2) =
      (fun t => ((f t) ^ 2 - (2 * a) * f t) + a ^ 2) := by
    funext t
    ring
  have hsplit :
      (∫ t, ((f t) ^ 2 - (2 * a) * f t) + a ^ 2 ∂ν) =
        (∫ t, (f t) ^ 2 - (2 * a) * f t ∂ν) + (∫ _ : Λ, a ^ 2 ∂ν) := by
    simpa only [Pi.sub_apply] using
      integral_add (hf2.sub (hf.const_mul (2 * a))) (integrable_const (a ^ 2))
  rw [heq, hsplit, integral_sub hf2 (hf.const_mul (2 * a)), integral_const_mul] at hp
  have hconst : (∫ _ : Λ, a ^ 2 ∂ν) = a ^ 2 := by simp
  rw [hconst] at hp
  dsimp [a] at hp
  nlinarith

/-- Main obstruction: no probability mixture can even match the one-node first moment
and the two-distinct-node product moment of any process in the Kingman moment class. -/
theorem no_mixed_iid_moments {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ) (h : WaitingMomentConditions μ W)
    (ν : Measure Λ) [IsProbabilityMeasure ν] (f : Λ → ℝ)
    (hf : Integrable f ν) (hf2 : Integrable (fun t => (f t) ^ 2) ν) (k : ℕ) :
    ¬ ((∫ t, f t ∂ν) = (∫ ω, meanStatistic W (k + 1) ω ∂μ) ∧
       (∫ t, (f t) ^ 2 ∂ν) = (∫ ω, pairStatistic W (k + 1) ω ∂μ)) := by
  rintro ⟨ha, hb⟩
  have hp := mixing_mean_square_nonnegative ν f hf hf2
  rw [ha, hb] at hp
  have hn := sampled_pair_covariance_negative μ W h k
  linarith

/-- The obstruction gives a sharp quantitative gap once the mean is matched. -/
theorem mixture_cross_gap {Λ : Type*} [MeasurableSpace Λ]
    (ν : Measure Λ) [IsProbabilityMeasure ν] (f : Λ → ℝ)
    (hf : Integrable f ν) (hf2 : Integrable (fun t => (f t) ^ 2) ν) (k : ℕ)
    (ha : (∫ t, f t ∂ν) = nodeMean (k + 1)) :
    -nodeCov (k + 1) ≤ (∫ t, (f t) ^ 2 ∂ν) - nodePair (k + 1) := by
  have hp := mixing_mean_square_nonnegative ν f hf hf2
  rw [ha] at hp
  unfold nodeCov
  linarith

/-- A deterministic mixing mean attains the gap, so the moment separation is sharp. -/
theorem constant_mixing_attains_gap {Λ : Type*} [MeasurableSpace Λ]
    (ν : Measure Λ) [IsProbabilityMeasure ν] (k : ℕ) :
    (∫ _ : Λ, nodeMean (k + 1) ∂ν) = nodeMean (k + 1) ∧
    (∫ _ : Λ, (nodeMean (k + 1)) ^ 2 ∂ν) - nodePair (k + 1) =
      -nodeCov (k + 1) := by
  constructor
  · simp
  · simp only [nodeCov]
    have hconst : (∫ _ : Λ, (nodeMean (k + 1)) ^ 2 ∂ν) =
        (nodeMean (k + 1)) ^ 2 := by simp
    rw [hconst]
    ring

end KingmanMixture
