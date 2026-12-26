module

public import CharacterEvidence.Profile

public section

open scoped BigOperators

namespace CharacterEvidence

private def allCopied : Profile 6 := ⟨![6, 0, 0, 0, 0, 0], by decide⟩
private def noCopies : Profile 6 := ⟨![1, 1, 1, 1, 1, 1], by decide⟩
private def paired : Profile 6 := ⟨![2, 2, 2, 0, 0, 0], by decide⟩
private def fiveOne : Profile 6 := ⟨![5, 1, 0, 0, 0, 0], by decide⟩
private def fourOneOne : Profile 6 := ⟨![4, 1, 1, 0, 0, 0], by decide⟩

private theorem all_stats : blockCount allCopied = 1 ∧ pairShare allCopied = 1 := by
  exact ⟨by decide, by norm_num [pairShare, allCopied, Fin.sum_univ_succ, Nat.choose]⟩

private theorem none_stats : blockCount noCopies = 6 ∧ pairShare noCopies = 0 := by
  exact ⟨by decide, by norm_num [pairShare, noCopies, Fin.sum_univ_succ, Nat.choose]⟩

private theorem pairs_stats : blockCount paired = 3 ∧ pairShare paired = 1/5 := by
  exact ⟨by decide, by norm_num [pairShare, paired, Fin.sum_univ_succ, Nat.choose]⟩

private theorem five_stats : blockCount fiveOne = 2 ∧ pairShare fiveOne = 2/3 := by
  exact ⟨by decide, by norm_num [pairShare, fiveOne, Fin.sum_univ_succ, Nat.choose]⟩

private theorem four_stats : blockCount fourOneOne = 3 ∧ pairShare fourOneOne = 2/5 := by
  exact ⟨by decide, by norm_num [pairShare, fourOneOne, Fin.sum_univ_succ, Nat.choose]⟩

private noncomputable abbrev weakA : ℝ := 17 / 256
private noncomputable abbrev weakB : ℝ := 9 / 256
private noncomputable abbrev maxHalf : ℝ :=
  (3 * weakA^2 + 5 * weakA^3) / (3 * weakB^2 + 5 * weakB^3)
private noncomputable abbrev supportingSlope : ℝ := -1445 / 1110016

private theorem support_half (x : Profile 6) :
    weakA ^ blockCount x - maxHalf * weakB ^ blockCount x ≤
      supportingSlope * (pairShare x - 1/2) := by
  obtain ⟨hmin, hmax⟩ := block_count_bounds (by decide) x
  calc
    _ ≤ supportingSlope * (concentratedShare 6 (blockCount x) - 1/2) := by
      interval_cases (blockCount x) <;>
        norm_num [concentratedShare, weakA, weakB, maxHalf, supportingSlope, Nat.choose]
    _ ≤ _ := mul_le_mul_of_nonpos_left (sub_le_sub_right (pair_share_le_concentrated x) _)
      (by norm_num [supportingSlope])

private theorem half_greatest : IsGreatest (feasibleRatios 6 weakA weakB (1/2)) maxHalf := by
  constructor
  · refine ⟨mixProfiles fiveOne fourOneOne (5/8),
      mix_profiles_law _ _ _ (by norm_num) (by norm_num), ?_, ?_⟩
    · rw [mix_profiles_mean, five_stats.2, four_stats.2]
      norm_num
    · rw [mix_profiles_likelihood, mix_profiles_likelihood, five_stats.1, four_stats.1]
      norm_num [maxHalf, weakA, weakB]
  · rintro val ⟨w, hw, hc, rfl⟩
    exact likelihood_ratio_upper w hw weakA weakB (1/2) maxHalf supportingSlope
      (by norm_num [weakB]) hc support_half

/-- Opposite decisions share a pairwise correlation, and the half-correlation bound is attained. -/
theorem six_character_decisions :
    let a := (17 / 256 : ℝ)
    let b := (9 / 256 : ℝ)
    let strong := (193 / 49 : ℝ)
    let lowerWitness := (a + 4*a^6) / (b + 4*b^6)
    let upperWitness := (a/b)^3
    let maxAtHalf := (3*a^2 + 5*a^3) / (3*b^2 + 5*b^3)
    lowerWitness ∈ feasibleRatios 6 a b (1/5) ∧
    upperWitness ∈ feasibleRatios 6 a b (1/5) ∧
    lowerWitness < strong ∧ strong < upperWitness ∧
    IsGreatest (feasibleRatios 6 a b (1/2)) maxAtHalf ∧
    maxAtHalf < strong := by
  dsimp only
  refine ⟨?_, ?_, by norm_num, by norm_num, half_greatest, by norm_num⟩
  · refine ⟨mixProfiles allCopied noCopies (4/5),
      mix_profiles_law _ _ _ (by norm_num) (by norm_num), ?_, ?_⟩
    · rw [mix_profiles_mean, all_stats.2, none_stats.2]
      norm_num
    · rw [mix_profiles_likelihood, mix_profiles_likelihood, all_stats.1, none_stats.1]
      norm_num
  · refine ⟨mixProfiles paired paired 0,
      mix_profiles_law _ _ _ (by norm_num) (by norm_num), ?_, ?_⟩
    · rw [mix_profiles_mean, pairs_stats.2]
      norm_num
    · rw [mix_profiles_likelihood, mix_profiles_likelihood, pairs_stats.1]
      norm_num

end CharacterEvidence
