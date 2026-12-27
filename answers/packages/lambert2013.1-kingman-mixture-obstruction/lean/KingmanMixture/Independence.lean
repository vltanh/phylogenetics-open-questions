import KingmanMixture.Measure

/-! A constructor deriving every aggregate integrability and cross-moment field from
actual probabilistic independence and one-dimensional waiting-time data. -/

namespace KingmanMixture

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Fresh independent gaps with the Kingman one-dimensional first two moments satisfy
all hypotheses used by the obstruction. Independence is between the fresh gap and the
older total age; mutual independence of all gaps is more than is needed. -/
theorem independent_gap_moment_conditions {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ)
    (hw : ∀ k, Integrable (W k) μ)
    (hw2 : ∀ k, Integrable (fun ω => (W k ω) ^ 2) μ)
    (hind : ∀ k, IndepFun (W (k + 1)) (totalAge W k) μ)
    (h0 : (∫ ω, W 0 ω ∂μ) = 1)
    (h02 : (∫ ω, (W 0 ω) ^ 2 ∂μ) = 2)
    (hm : ∀ k, (∫ ω, W (k + 1) ω ∂μ) = gapMean k)
    (hm2 : ∀ k, (∫ ω, (W (k + 1) ω) ^ 2 ∂μ) = 2 * (gapMean k) ^ 2) :
    WaitingMomentConditions μ W := by
  have ht : ∀ k, Integrable (totalAge W k) μ := by
    intro k
    induction k with
    | zero =>
        have heq : totalAge W 0 = W 0 := by
          funext ω
          simp [totalAge, nodeAges, ageSum]
        rw [heq]
        exact hw 0
    | succ k ih =>
        have heq : totalAge W (k + 1) =
            (fun ω => totalAge W k ω + ((k : ℝ) + 2) * W (k + 1) ω) := by
          funext ω
          exact totalAge_succ W k ω
        rw [heq]
        exact ih.add ((hw (k + 1)).const_mul ((k : ℝ) + 2))
  have hc : ∀ k, Integrable (fun ω => W (k + 1) ω * totalAge W k ω) μ := by
    intro k
    exact (hind k).integrable_mul (hw (k + 1)) (ht k)
  have ht2 : ∀ k, Integrable (fun ω => (totalAge W k ω) ^ 2) μ := by
    intro k
    induction k with
    | zero => simpa [totalAge, nodeAges, ageSum] using hw2 0
    | succ k ih =>
        have heq : (fun ω => (totalAge W (k + 1) ω) ^ 2) =
            (fun ω => ((totalAge W k ω) ^ 2 +
              (2 * ((k : ℝ) + 2)) * (W (k + 1) ω * totalAge W k ω)) +
                ((k : ℝ) + 2) ^ 2 * (W (k + 1) ω) ^ 2) := by
          funext ω
          rw [totalAge_succ]
          ring
        rw [heq]
        exact (ih.add ((hc k).const_mul (2 * ((k : ℝ) + 2)))).add
          ((hw2 (k + 1)).const_mul (((k : ℝ) + 2) ^ 2))
  have hq : ∀ k, Integrable (squaredAgeSum W k) μ := by
    intro k
    induction k with
    | zero =>
        have heq : squaredAgeSum W 0 = (fun ω => (W 0 ω) ^ 2) := by
          funext ω
          simp [squaredAgeSum, nodeAges, ageSquareSum]
        rw [heq]
        exact hw2 0
    | succ k ih =>
        have heq : squaredAgeSum W (k + 1) =
            (fun ω => (squaredAgeSum W k ω +
              2 * (W (k + 1) ω * totalAge W k ω)) +
                ((k : ℝ) + 2) * (W (k + 1) ω) ^ 2) := by
          funext ω
          rw [squaredAgeSum_succ]
          ring
        rw [heq]
        exact (ih.add ((hc k).const_mul 2)).add
          ((hw2 (k + 1)).const_mul ((k : ℝ) + 2))
  refine {
    total_integrable := ht
    totalSq_integrable := ht2
    squareSum_integrable := hq
    wait_integrable := hw
    waitSq_integrable := hw2
    cross_integrable := hc
    initial_mean := h0
    initial_second := h02
    wait_mean := hm
    wait_second := hm2
    cross_moment := ?_ }
  intro k
  calc
    (∫ ω, W (k + 1) ω * totalAge W k ω ∂μ) =
        (∫ ω, W (k + 1) ω ∂μ) * (∫ ω, totalAge W k ω ∂μ) :=
      (hind k).integral_fun_mul_eq_mul_integral
        (hw (k + 1)).aestronglyMeasurable (ht k).aestronglyMeasurable
    _ = gapMean k * (∫ ω, totalAge W k ω ∂μ) := by rw [hm]

/-- The total age is a weighted sum of exactly the already drawn gaps. -/
lemma totalAge_weighted_sum {Ω : Type*} (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    totalAge W k ω = ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) * W j ω := by
  induction k with
  | zero => simp [totalAge, nodeAges, ageSum]
  | succ k ih =>
      rw [totalAge_succ, Finset.sum_range_succ, ih]
      push_cast
      ring

/-- Mutual independence of all gaps implies the weaker fresh-gap independence used above. -/
theorem fresh_gap_independence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ) (hind : iIndepFun W μ)
    (hmeas : ∀ j, AEMeasurable (W j) μ) (k : ℕ) :
    IndepFun (W (k + 1)) (totalAge W k) μ := by
  let Z : ℕ → Ω → ℝ := fun j ω => ((j : ℝ) + 1) * W j ω
  have hZ : iIndepFun Z μ := hind.comp
    (fun j (x : ℝ) => ((j : ℝ) + 1) * x) (fun _ => measurable_const.mul measurable_id)
  have hZmeas : ∀ j, AEMeasurable (Z j) μ := by
    intro j
    exact (measurable_const.mul measurable_id).comp_aemeasurable (hmeas j)
  have hs : IndepFun (∑ j ∈ Finset.range (k + 1), Z j) (Z (k + 1)) μ :=
    hZ.indepFun_finsetSum_of_notMem₀ hZmeas (by simp)
  have hsum : (∑ j ∈ Finset.range (k + 1), Z j) = totalAge W k := by
    funext ω
    simpa only [Finset.sum_apply, Z] using (totalAge_weighted_sum W k ω).symm
  have hrecover : (fun ω => Z (k + 1) ω / ((k : ℝ) + 2)) = W (k + 1) := by
    funext ω
    dsimp [Z]
    have hd : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hd]
    ring
  have hc := hs.comp measurable_id (measurable_id.div_const ((k : ℝ) + 2))
  change IndepFun (∑ j ∈ Finset.range (k + 1), Z j)
    (fun ω => Z (k + 1) ω / ((k : ℝ) + 2)) μ at hc
  rw [hsum, hrecover] at hc
  exact hc.symm

end KingmanMixture
