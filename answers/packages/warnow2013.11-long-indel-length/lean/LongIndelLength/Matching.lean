module

public import LongIndelLength.Defs

@[expose] public section

namespace LongIndelLengthProof

open LongIndelLength MeasureTheory Finset

private theorem freq_bounds {Pair : Type*} (S T : Finset Pair) (p : Pair → Prop)
    [DecidablePred p] (d : ℕ) (hs : S.Nonempty) (hc : S.card ≤ d) (h : T ⊆ S) :
    ((T.filter p).card : ℝ) / d ≤ ((S.filter p).card : ℝ) / S.card ∧
    ((S.filter p).card : ℝ) / S.card ≤ 1 - ((T.filter (fun x => ¬p x)).card : ℝ) / d := by
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hle (r : Pair → Prop) [DecidablePred r] :
      ((T.filter r).card : ℝ) / d ≤ ((S.filter r).card : ℝ) / S.card := by
    refine (div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hc)).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset_filter r h)) hpos.le
  refine ⟨hle p, ?_⟩
  rw [le_sub_iff_add_le]
  apply (add_le_add le_rfl (hle fun x => ¬p x)).trans
  rw [← add_div, ← Nat.cast_add, card_filter_add_card_filter_not, div_self hpos.ne']

/-- Theorem 1, valid for an estimated matching that depends on the letters. -/
theorem matching_error {Pair State : Type*} [DecidableEq Pair] [DecidableEq State]
    (truth estimated : Finset Pair) (hTruth : truth.Nonempty) (hEst : estimated.Nonempty)
    (letters : Pair → State) (symbol : State) :
    |frequency truth letters symbol - frequency estimated letters symbol| ≤
      alignmentTolerance truth estimated := by
  let d := max truth.card estimated.card
  let p := fun x => letters x = symbol
  have h₁ := freq_bounds truth (truth ∩ estimated) p d hTruth (le_max_left _ _) inter_subset_left
  have h₂ := freq_bounds estimated (truth ∩ estimated) p d hEst (le_max_right _ _) inter_subset_right
  have hsum : (((truth ∩ estimated).filter p).card : ℝ) / d +
      (((truth ∩ estimated).filter fun x => ¬p x).card : ℝ) / d =
      ((truth ∩ estimated).card : ℝ) / d := by
    rw [← add_div, ← Nat.cast_add, card_filter_add_card_filter_not]
  unfold frequency alignmentTolerance
  dsimp [p, d] at h₁ h₂ hsum
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Theorem 1, the conditional Hoeffding bounds for the actual
pairwise samples enter through the individual bad-event estimates. -/
theorem conditional_error_union {Ω Pair : Type*} [MeasurableSpace Ω] [Fintype Pair]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (wrong toleranceHolds : Set Ω) (bad : Pair → Set Ω)
    (alphabet : ℕ) (coverage tolerance : Pair → ℝ) (entryLimit : ℝ)
    (_hBad : ∀ j, MeasurableSet (bad j))
    (hInclusion : wrong ∩ toleranceHolds ⊆ ⋃ j, bad j)
    (hBounds : ∀ j, P.real (bad j) ≤
      2 * (alphabet : ℝ) ^ 2 * Real.exp (-2 * coverage j * (entryLimit - tolerance j) ^ 2)) :
    P.real (wrong ∩ toleranceHolds) ≤
      conditionalFailure alphabet coverage tolerance entryLimit := by
  exact (measureReal_mono hInclusion).trans <|
    (measureReal_iUnion_fintype_le bad).trans <| sum_le_sum fun j _ => hBounds j

private theorem exp_budget (a b δ : ℝ) (ha : 0 < a) (hd : 0 < δ)
    (h : Real.log (2*a/δ) ≤ b) : a * Real.exp (-b) ≤ δ / 2 := by
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity), div_le_iff₀ hd] at he
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- Equation (7), the stated root-length requirement controls the two errors. -/
theorem root_length_requirement (pairs alphabet : ℕ)
    (rootLength survival exponent entryMargin delta : ℝ)
    (hPairs : 0 < pairs) (hAlphabet : 0 < alphabet)
    (hSurvival : 0 < survival) (hExponent : 0 < exponent)
    (hMargin : 0 < entryMargin) (hDelta : 0 < delta ∧ delta < 1)
    (hLength : lengthNeeded pairs alphabet survival exponent entryMargin delta ≤ rootLength) :
    (pairs : ℝ) * Real.exp (-rootLength * survival * exponent) +
        2 * (pairs : ℝ) * (alphabet : ℝ) ^ 2 *
          Real.exp (-rootLength * survival * entryMargin ^ 2) ≤ delta := by
  unfold lengthNeeded at hLength
  rw [div_le_iff₀ hSurvival, max_le_iff, div_le_iff₀ hExponent,
    div_le_iff₀ (sq_pos_of_pos hMargin)] at hLength
  have h₁ := exp_budget pairs _ delta (by positivity) hDelta.1 hLength.1
  have h₂ := exp_budget (2*pairs*(alphabet : ℝ)^2) (rootLength*survival*entryMargin^2)
    delta (by positivity) hDelta.1 (by convert hLength.2 using 2; ring)
  simp only [neg_mul]
  linarith

end LongIndelLengthProof
