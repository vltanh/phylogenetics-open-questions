module
public import FastMulRFS.CounterexampleDefs
public import FastMulRFS.Splits
public import FastMulRFS.CounterexampleFiniteRival

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FastMulRFS.Counterexample

/-- The candidates share three of their four internal splits. Formal part of `lem:yhk`. -/
theorem candidate_split_sets :
    trueSplits = {{{0,6},{1,2,3,4,5}},{{0,1,6},{2,3,4,5}},
      {{0,1,2,6},{3,4,5}},{{0,1,2,3,6},{4,5}}} ∧
    rivalSplits = {{{0,6},{1,2,3,4,5}},{{0,1,6},{2,3,4,5}},
      {{0,1,4,5,6},{2,3}},{{0,1,2,3,6},{4,5}}} := by decide +kernel

/-- Formal part of `lem:yhk`. -/
theorem candidate_one_split :
    (trueSplits \ rivalSplits).card = 1 ∧
    (rivalSplits \ trueSplits).card = 1 := by decide +kernel

/-- This holds for every observation, including missing species and
arbitrarily many copies; it follows from literal RF split influence. Formal part of `lem:yhk`. -/
theorem score_difference_bounds (o : Observation Split) :
    -1 ≤ scoreDifference o ∧ scoreDifference o ≤ 1 := by
  have hA := score_gain_le trueSplits rivalSplits o
  have hB := score_gain_le rivalSplits trueSplits o
  rw [candidate_one_split.2] at hA
  rw [candidate_one_split.1] at hB
  unfold scoreDifference
  omega

/-- With the outgroup absent and at most five ingroup species retained,
both candidate restrictions have equally many internal splits, all of type
2|(m-2). Exchangeability therefore gives equal expected scores. Formal part of `lem:yhk`. -/
theorem partial_split_histograms :
    ∀ R : Finset Taxon, R ⊆ ingroup → R.card ≤ 5 →
      (restricted trueSplits R).card = (restricted rivalSplits R).card ∧
      (∀ s ∈ restricted trueSplits R, hasPair s) ∧
      (∀ s ∈ restricted rivalSplits R, hasPair s) := by
  let decidePair (s : Split) : Decidable (hasPair s) := by
    unfold hasPair
    exact Finset.decidableExistsAndFinset
  let decideSet (S : Finset Split) : Decidable (∀ s ∈ S, hasPair s) :=
    Finset.decidableDforallFinset
  intro R
  fin_cases R <;> decide


/-- Exhaustive integer counts over all 2700 equally likely six-tip ranked
pair-merger histories. No native evaluator or probability oracle is used. Formal part of `lem:yhk`. -/
theorem yule_six_counts :
    yuleSix.length = 2700 ∧ sixCount splitTwo false = 396 ∧
    sixCount splitThree false = 216 ∧ sixCount cladeTwo true = 360 ∧
    sixCount cladeThree true = 135 := by
  exact ⟨yule_length_checked, split_two_checked, split_three_checked, clade_two_checked, clade_three_checked⟩

/-- Formal part of `lem:yhk`. -/
theorem rival_complete_count : rivalCount = 2 := by
  exact rival_count_checked

/-- Formal part of `lem:yhk`. -/
theorem yule_six_probabilities :
    (sixCount splitTwo false : ℚ) / yuleSix.length = 11/75 ∧
    (sixCount splitThree false : ℚ) / yuleSix.length = 2/25 ∧
    (sixCount cladeTwo true : ℚ) / yuleSix.length = 2/15 ∧
    (sixCount cladeThree true : ℚ) / yuleSix.length = 1/20 := by
  rcases yule_six_counts with ⟨h0,h1,h2,h3,h4⟩
  norm_num [h0,h1,h2,h3,h4]

/-- Six independent uniform species marks are all distinct with probability
6!/6^6. The displayed products are the exact score contributions. Formal part of `lem:yhk`. -/
theorem six_distinct_signal :
    (Nat.factorial 6 : ℝ)/6^6*((11/75 : ℝ)-2/25) = 1/972 ∧
    (Nat.factorial 6 : ℝ)/6^6*((2/15 : ℝ)-1/20) = 5/3888 ∧
    (1/972 : ℝ) < 5/3888 := by norm_num

end FastMulRFS.Counterexample
