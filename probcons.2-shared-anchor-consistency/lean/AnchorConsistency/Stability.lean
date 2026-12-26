import AnchorConsistency.Kernel
import AnchorConsistency.Concentration

noncomputable section
open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory
namespace AnchorConsistency

variable {S R : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R]

/-- The block-mass bound removes any factor depending on sequence length. -/
theorem consistency_lipschitz (owner : R → S) (P Q : Matrix R R ℝ)
    (hP : ValidKernel owner P) (hQ : ValidKernel owner Q)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : EntryClose P Q ε) :
    EntryClose (consistency owner P) (consistency owner Q) (2 * ε) := by
  intro a b
  by_cases hab : owner a = owner b
  · have hzero : consistency owner P a b - consistency owner Q a b = 0 := by
      simp [consistency, resetIdentity, hab]
    rw [hzero, abs_zero]
    exact mul_nonneg (by norm_num) hε
  · rw [consistency_matrix, consistency_matrix]
    simp only [resetIdentity, if_neg hab, Matrix.smul_apply, smul_eq_mul]
    have hc := count_pos S
    have hterm (r : R) : |P a r * P r b - Q a r * Q r b| ≤
        ε * P r b + Q a r * ε := by
      calc
        |P a r * P r b - Q a r * Q r b| =
            |(P a r - Q a r) * P r b + Q a r * (P r b - Q r b)| := by congr 1; ring
        _ ≤ |(P a r - Q a r) * P r b| + |Q a r * (P r b - Q r b)| := abs_add_le _ _
        _ = |P a r - Q a r| * P r b + Q a r * |P r b - Q r b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hP.nonneg r b), abs_of_nonneg (hQ.nonneg a r)]
        _ ≤ ε * P r b + Q a r * ε := add_le_add
          (mul_le_mul_of_nonneg_right (hclose a r) (hP.nonneg r b))
          (mul_le_mul_of_nonneg_left (hclose r b) (hQ.nonneg a r))
    have hsum : |(P * P) a b - (Q * Q) a b| ≤
        2 * (Fintype.card S : ℝ) * ε := by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ r : R, |P a r * P r b - Q a r * Q r b| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : R, (ε * P r b + Q a r * ε) := Finset.sum_le_sum (fun r hr => hterm r)
        _ = ε * (∑ r : R, P r b) + (∑ r : R, Q a r) * ε := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        _ ≤ ε * Fintype.card S + Fintype.card S * ε := add_le_add
          (mul_le_mul_of_nonneg_left (kernel_total_column owner P hP b) hε)
          (mul_le_mul_of_nonneg_right (kernel_total_row owner Q hQ a) hε)
        _ = _ := by ring
    calc
      _ = (Fintype.card S : ℝ)⁻¹ * |(P * P) a b - (Q * Q) a b| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hc.le)]
      _ ≤ (Fintype.card S : ℝ)⁻¹ * (2 * (Fintype.card S : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le)
      _ = 2 * ε := by field_simp [hc.ne']; ring

theorem iterate_lipschitz (owner : R → S) (P Q : Matrix R R ℝ)
    (hP : ValidKernel owner P) (hQ : ValidKernel owner Q)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : EntryClose P Q ε) (r : ℕ) :
    EntryClose (iterateConsistency owner r P) (iterateConsistency owner r Q) (2 ^ r * ε) := by
  induction r with
  | zero => simpa [iterateConsistency] using hclose
  | succ r ih =>
      have h := consistency_lipschitz owner _ _ (iterate_valid owner P hP r)
        (iterate_valid owner Q hQ r) (mul_nonneg (by positivity) hε) ih
      simpa [iterateConsistency, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

/-- The concentration bound applies to actual within-anchor products of
match-marginal blocks; identity reset introduces no additional error. -/
theorem posterior_anchor_concentration
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    (owner : R → S) (P : Matrix R R ℝ) (hP : ValidKernel owner P)
    (Z : Fin k → Ω → S) (hZ : ∀ i, Measurable (Z i))
    (hIndependent : iIndepFun Z μ) (hUniform : UniformExpectations Z μ)
    (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ a b, ε ≤
      |sampledKernel owner P (fun i => Z i ω) a b - consistency owner P a b|} ≤
      2 * ((Fintype.card R : ℝ) ^ 2) * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
  classical
  let g : (R × R) → S → ℝ := fun ab s => anchorProduct owner P s ab.1 ab.2
  have hg : ∀ ab s, g ab s ∈ Set.Icc (0 : ℝ) 1 := by
    intro ab s
    exact ⟨anchor_nonnegative owner P hP s ab.1 ab.2,
      anchor_le_one owner P hP s ab.1 ab.2⟩
  have hcontain : {ω | ∃ a b, ε ≤
      |sampledKernel owner P (fun i => Z i ω) a b - consistency owner P a b|} ⊆
      {ω | ∃ ab, ε ≤ |empiricalMean Z (g ab) ω - populationMean (g ab)|} := by
    rintro ω ⟨a,b,hab⟩
    by_cases heq : owner a = owner b
    · have hz : ε ≤ (0 : ℝ) := by
        simpa [sampledKernel, consistency, resetIdentity, heq] using hab
      exact False.elim (not_le_of_gt hε hz)
    · refine ⟨(a,b), ?_⟩
      simpa [sampledKernel, consistency, resetIdentity, heq,
        empiricalMean, populationMean, g] using hab
  calc
    _ ≤ μ.real {ω | ∃ ab, ε ≤ |empiricalMean Z (g ab) ω - populationMean (g ab)|} :=
      measureReal_mono hcontain
    _ ≤ 2 * (Fintype.card (R × R) : ℝ) * Real.exp (-2 * (k : ℝ) * ε ^ 2) :=
      shared_anchor_concentration Z hZ hIndependent hUniform g hg hk hε.le
    _ = _ := by simp [Fintype.card_prod, pow_two]

/-- After the sampled first round, all subsequent rounds are exact transformations
of its compact representation. The comparison remains against full consistency. -/
theorem sampled_rounds_error {k : ℕ} (hk : 0 < k) (owner : R → S)
    (P : Matrix R R ℝ) (hP : ValidKernel owner P) (z : Fin k → S)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : EntryClose (sampledKernel owner P z) (consistency owner P) ε) (r : ℕ) :
    EntryClose (iterateConsistency owner r (sampledKernel owner P z))
      (iterateConsistency owner r (consistency owner P)) (2 ^ r * ε) :=
  iterate_lipschitz owner _ _ (sampled_valid hk owner P hP z)
    (consistency_valid owner P hP) hε hclose r

end AnchorConsistency
