module

public import InheritanceMoments.Pulse

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace InheritanceMoments

theorem second_zero_of_mean_zero (μ : Law) (hm : moment μ 1 = 0) : moment μ 2 = 0 := by
  have h0 := moment_nonneg μ 2
  have h1 := second_le_mean μ
  linarith

theorem second_pos_of_mean_ne_zero (μ : Law) (hm : moment μ 1 ≠ 0) : 0 < moment μ 2 := by
  have h := mean_sq_le_second μ
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hm) h

theorem supportPoint_nonneg (μ : Law) : 0 ≤ supportPoint μ := by
  unfold supportPoint
  split_ifs
  · exact le_rfl
  · exact div_nonneg (moment_nonneg μ 2) (moment_nonneg μ 1)

theorem supportPoint_le_one (μ : Law) : supportPoint μ ≤ 1 := by
  unfold supportPoint
  split_ifs with hm
  · norm_num
  · have hp : 0 < moment μ 1 := lt_of_le_of_ne (moment_nonneg μ 1) (Ne.symm hm)
    exact (div_le_one hp).mpr (second_le_mean μ)

theorem supportWeight_nonneg (μ : Law) : 0 ≤ supportWeight μ := by
  unfold supportWeight
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (moment_nonneg μ 2)

theorem supportWeight_le_one (μ : Law) : supportWeight μ ≤ 1 := by
  unfold supportWeight
  split_ifs with hm
  · norm_num
  · exact (div_le_one (second_pos_of_mean_ne_zero μ hm)).mpr (mean_sq_le_second μ)

theorem compressed_mean (μ : Law) : supportWeight μ * supportPoint μ = moment μ 1 := by
  by_cases hm : moment μ 1 = 0
  · simp [supportWeight, supportPoint, hm]
  · have hs := (second_pos_of_mean_ne_zero μ hm).ne'
    simp only [supportWeight, supportPoint, ite_eq_right hm]
    field_simp

theorem compressed_second (μ : Law) : supportWeight μ * supportPoint μ ^ 2 = moment μ 2 := by
  by_cases hm : moment μ 1 = 0
  · simp [supportWeight, supportPoint, hm, second_zero_of_mean_zero μ hm]
  · have hs := (second_pos_of_mean_ne_zero μ hm).ne'
    simp only [supportWeight, supportPoint, ite_eq_right hm]
    field_simp

theorem twoPoint_moment (x w : unitInterval) (k : ℕ) :
    moment (twoPointLaw x w) k = (w : ℝ) * (x : ℝ) ^ k + (1 - (w : ℝ)) * 0 ^ k := by
  simp [moment, twoPointLaw, integral_bernoulliMeasure, smul_eq_mul]

theorem project_support (μ : Law) :
    (Set.projIcc 0 1 zero_le_one (supportPoint μ) : ℝ) = supportPoint μ ∧
    (Set.projIcc 0 1 zero_le_one (supportWeight μ) : ℝ) = supportWeight μ := by
  rw [Set.projIcc_of_mem zero_le_one (show supportPoint μ ∈ unitInterval from
    ⟨supportPoint_nonneg μ, supportPoint_le_one μ⟩),
    Set.projIcc_of_mem zero_le_one (show supportWeight μ ∈ unitInterval from
    ⟨supportWeight_nonneg μ, supportWeight_le_one μ⟩)]
  exact ⟨rfl, rfl⟩

theorem compressed_sameMoments (μ : Law) : SameMoments μ (compressedLaw μ) 2 := by
  intro k hk
  have he : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases he with rfl | rfl | rfl
  · simp
  · simpa [compressedLaw, twoPoint_moment, (project_support μ).1, (project_support μ).2] using (compressed_mean μ).symm
  · simpa [compressedLaw, twoPoint_moment, (project_support μ).1, (project_support μ).2] using (compressed_second μ).symm

/-- Every probability law on [0,1] has a nonnegative two-node representative for
all observations using at most two routing decisions at this pulse. -/
theorem two_atom_representation (μ : Law) :
    ∃ x w : unitInterval, SameMoments μ (twoPointLaw x w) 2 := by
  exact ⟨Set.projIcc 0 1 zero_le_one (supportPoint μ),
    Set.projIcc 0 1 zero_le_one (supportWeight μ),
    compressed_sameMoments μ⟩

/-- An exact wrapper around a fixed-inheritance likelihood evaluator. -/
theorem two_call_reduction (μ : Law) :
    0 ≤ supportPoint μ ∧ supportPoint μ ≤ 1 ∧
    0 ≤ supportWeight μ ∧ supportWeight μ ≤ 1 ∧
    ∀ c K, pulseAverage μ c K =
      (1 - supportWeight μ) * pulseLikelihood c K 0 +
      supportWeight μ * pulseLikelihood c K (supportPoint μ) := by
  refine ⟨supportPoint_nonneg μ, supportPoint_le_one μ,
    supportWeight_nonneg μ, supportWeight_le_one μ, ?_⟩
  intro c K
  calc
    pulseAverage μ c K = pulseAverage (compressedLaw μ) c K :=
      pulseAverage_eq_of_moments (compressed_sameMoments μ 1 (by omega))
        (compressed_sameMoments μ 2 (by omega)) c K
    _ = _ := by
      simp [pulseAverage, compressedLaw, twoPointLaw, integral_bernoulliMeasure, smul_eq_mul,
        (project_support μ).1, (project_support μ).2]
      ring

theorem examples_sameMoments : SameMoments exampleLawA exampleLawB 2 := by
  intro k hk
  have he : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases he with rfl | rfl | rfl <;>
    norm_num [moment, exampleLawA, exampleLawB, integral_bernoulliMeasure,
      quarter, threeQuarters, half, eighth, twoThirds, nineThirteenths, smul_eq_mul]

theorem examples_distinct : exampleLawA ≠ exampleLawB := by
  intro he
  have h := congrArg (fun μ => moment μ 3) he
  norm_num [moment, exampleLawA, exampleLawB, integral_bernoulliMeasure,
    quarter, threeQuarters, half, eighth, twoThirds, nineThirteenths, smul_eq_mul] at h

theorem example_atoms_interior :
    (0 < (quarter : ℝ) ∧ (quarter : ℝ) < 1) ∧
    (0 < (threeQuarters : ℝ) ∧ (threeQuarters : ℝ) < 1) ∧
    (0 < (eighth : ℝ) ∧ (eighth : ℝ) < 1) ∧
    (0 < (twoThirds : ℝ) ∧ (twoThirds : ℝ) < 1) ∧
    (0 < (half : ℝ) ∧ (half : ℝ) < 1) ∧
    (0 < (nineThirteenths : ℝ) ∧ (nineThirteenths : ℝ) < 1) := by
  norm_num [quarter, threeQuarters, eighth, twoThirds, half, nineThirteenths]

/-- More independent loci cannot distinguish these different interior laws
under the stated two-lineage observation model. -/
theorem distinct_indistinguishable_laws : exampleLawA ≠ exampleLawB ∧
    ∀ c K, pulseAverage exampleLawA c K = pulseAverage exampleLawB c K := by
  refine ⟨examples_distinct, ?_⟩
  intro c K
  exact pulseAverage_eq_of_moments (examples_sameMoments 1 (by omega))
    (examples_sameMoments 2 (by omega)) c K

end InheritanceMoments
