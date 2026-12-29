module
public import FastMulRFSCritical.FiveDefs
public import FastMulRFSCritical.Influence

@[expose] public section

namespace FastMulRFSCritical.Five

theorem candidate_split_sets :
    trueSplits = {{{0,4},{1,2,3}},{{0,1,4},{2,3}}} ∧
    rivalSplits = {{{0,1},{2,3,4}},{{0,1,4},{2,3}}} := by decide +kernel

theorem candidate_one_split :
    (trueSplits \ rivalSplits).card = 1 ∧
    (rivalSplits \ trueSplits).card = 1 := by decide +kernel

theorem score_difference_bounds (o : Observation Split) :
    -1 ≤ scoreDifference o ∧ scoreDifference o ≤ 1 := by
  have hA := score_gain_le trueSplits rivalSplits o
  have hB := score_gain_le rivalSplits trueSplits o
  rw [candidate_one_split.2] at hA
  rw [candidate_one_split.1] at hB
  unfold scoreDifference
  omega

theorem without_outgroup :
    ∀ R : Finset Taxon, R ⊆ ingroup → restricted trueSplits R = restricted rivalSplits R := by
  decide +kernel

theorem partial_split_histograms :
    ∀ R : Finset Taxon, R.card ≤ 4 →
      (restricted trueSplits R).card = (restricted rivalSplits R).card ∧
      (R.card < 4 → restricted trueSplits R = ∅) ∧
      (R.card = 4 → (restricted trueSplits R).card = 1) := by
  decide +kernel

theorem partial_permutation (R : Finset Taxon) (h : R.card ≤ 4) :
    ∃ σ : Equiv.Perm Taxon, σ 4 = 4 ∧ R.image σ = R ∧
      (restricted trueSplits R).image (relabel σ) = restricted rivalSplits R := by
  have check : ∀ A : Finset Taxon, A.card ≤ 4 →
      ∃ i ∈ ({0,2,3} : Finset Taxon), A.image (Equiv.swap 0 i) = A ∧
        (restricted trueSplits A).image (relabel (Equiv.swap 0 i)) = restricted rivalSplits A := by
    decide +kernel
  obtain ⟨i,hi,hA,hR⟩ := check R h
  refine ⟨Equiv.swap 0 i, ?_, hA, hR⟩
  fin_cases i <;> first | decide | contradiction

theorem yule_four_counts :
    yuleFour.length = 18 ∧ splitCount {{0,1},{2,3,4}} = 4 ∧
      splitCount {{0,4},{1,2,3}} = 3 ∧ treeCount rivalSplits = 2 ∧ treeCount trueSplits = 1 := by
  decide +kernel

theorem signal :
    (Nat.factorial 4 : ℝ) / 4^4 *
      (((splitCount {{0,1},{2,3,4}} : ℝ) - splitCount {{0,4},{1,2,3}}) / yuleFour.length) =
        1/192 := by
  obtain ⟨hl,hb,hs,_⟩ := yule_four_counts
  norm_num [hl,hb,hs]

end FastMulRFSCritical.Five
