module

public import HardPolytomy.Model
import all HardPolytomy.Model

public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace HardPolytomy

theorem chart_retention_certificate {L : Type*}
    (face : Topology L) (observed population : Clade L → ℝ) (r : ℝ)
    (coordinateError : ∀ clade ∈ face, |observed clade - population clade| ≤ r)
    (margin : ∀ clade ∈ face, r < observed clade) :
    retains face population := by
  intro clade hc
  have h := (abs_le.mp (coordinateError clade hc)).2
  linarith [margin clade hc]

theorem contraction_card {L : Type*} [DecidableEq L] (binary : Topology L) :
    (oneEdgeContractions binary).card = binary.card := by
  unfold oneEdgeContractions
  apply Finset.card_image_of_injOn
  intro a ha b _ heq
  change binary.erase a = binary.erase b at heq
  by_contra hab
  have hmem : a ∈ binary.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  rw [← heq] at hmem
  exact Finset.notMem_erase _ _ hmem

theorem directional_contamination (eps drift margin : ℝ)
    (positiveFraction : 0 < eps) (fractionBelowOne : eps < 1)
    (nonpositiveDrift : drift ≤ 0) (marginPositive : 0 < margin) :
    0 < contaminationLength eps drift margin ∧
      (1 - eps) * drift + eps * contaminationLength eps drift margin = margin := by
  unfold contaminationLength
  constructor
  · refine div_pos ?_ positiveFraction
    have negDrift : (1 - eps) * drift ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr fractionBelowOne.le) nonpositiveDrift
    linarith
  · field_simp [positiveFraction.ne']
    ring

theorem contaminated_mean_distance (epsilon distance baseLoss newLoss : ℝ)
    (positive : 0 < epsilon) (_nonnegative : 0 ≤ distance)
    (strongConvexBound : baseLoss - 2 * epsilon * distance + distance ^ 2 ≤ newLoss)
    (meanMinimizes : newLoss ≤ baseLoss) :
    distance ≤ 2 * epsilon := by
  by_contra! h
  have ht : 0 < distance * (distance - 2 * epsilon) :=
    mul_pos (positive.trans (by linarith)) (sub_pos.mpr h)
  nlinarith

theorem null_closure_bounds_test_power (alpha power : ℝ)
    (closeNullLaw : ∀ delta : ℝ, 0 < delta → ∃ nullPower : ℝ,
      nullPower ≤ alpha ∧ |power - nullPower| ≤ delta) :
    power ≤ alpha := by
  by_contra! h
  obtain ⟨bound, upper, difference⟩ :=
    closeNullLaw ((power - alpha) / 2) (by linarith)
  linarith [(abs_le.mp difference).2]

theorem contamination_prefix_bound (eps : ℝ) (h₀ : 0 ≤ eps) (h₁ : eps ≤ 1) (n : ℕ) :
    1 - (1 - eps) ^ n ≤ (n : ℝ) * eps := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (1 - eps) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr h₁) (by linarith)
    calc
      _ = (1 - (1 - eps) ^ n) + eps * (1 - eps) ^ n := by rw [pow_succ]; ring
      _ ≤ (n : ℝ) * eps + eps * 1 :=
        add_le_add ih (mul_le_mul_of_nonneg_left hpow h₀)
      _ = _ := by push_cast; ring

theorem normal_fold_absolute_bound {L : Type*} (length : Clade L → ℝ)
    (resolving : Fin 3 → Clade L) (j : Fin 3) (radius : ℝ)
    (nonnegative : ∀ k, 0 ≤ length (resolving k))
    (totalBound : ∑ k, length (resolving k) ≤ radius) :
    |normalFold length resolving j| ≤ radius := by
  have termBound : length (resolving j) ≤ ∑ k, length (resolving k) :=
    Finset.single_le_sum (fun k _ => nonnegative k) (Finset.mem_univ j)
  rw [normalFold, abs_le]
  constructor <;> linarith [nonnegative j]

theorem adaptive_witness_inclusion {Ω : Type*} (k : ℕ)
    (reject localFailure : Ω → ℕ → Prop) (witnessCrosses : Fin k → Ω → ℕ → Prop)
    (witness : ∀ sample n, reject sample n → ¬ localFailure sample n →
      ∃ j, witnessCrosses j sample n) :
    everEvent reject ⊆ everEvent localFailure ∪ ⋃ j, everEvent (witnessCrosses j) := by
  classical
  rintro sample ⟨n, hn⟩
  by_cases failed : localFailure sample n
  · exact Or.inl ⟨n, failed⟩
  · obtain ⟨j, hj⟩ := witness sample n hn failed
    exact Or.inr (Set.mem_iUnion.mpr ⟨j, n, hj⟩)

theorem level_from_finitely_many_witnesses {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (k : ℕ) (loc fold : ℝ≥0∞) (kPositive : 0 < k)
    (reject localFailure : Ω → ℕ → Prop) (witnessCrosses : Fin k → Ω → ℕ → Prop)
    (witness : ∀ sample n, reject sample n → ¬ localFailure sample n →
      ∃ j, witnessCrosses j sample n)
    (certificateBudget : μ (everEvent localFailure) ≤ loc)
    (witnessBudget : ∀ j, μ (everEvent (witnessCrosses j)) ≤ fold / (k : ℝ≥0∞)) :
    μ (everEvent reject) ≤ loc + fold := by
  have hk : (k : ℝ≥0∞) ≠ 0 := by positivity
  have hfin : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  calc
    _ ≤ μ (everEvent localFailure ∪ ⋃ j, everEvent (witnessCrosses j)) :=
      measure_mono (adaptive_witness_inclusion k reject localFailure witnessCrosses witness)
    _ ≤ μ (everEvent localFailure) + μ (⋃ j, everEvent (witnessCrosses j)) := measure_union_le _ _
    _ ≤ loc + ∑' j, μ (everEvent (witnessCrosses j)) :=
      add_le_add certificateBudget (measure_iUnion_le _)
    _ ≤ loc + ∑' _ : Fin k, fold / (k : ℝ≥0∞) :=
      add_le_add_right (tsum_le_tsum witnessBudget) loc
    _ = loc + fold := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm (k : ℝ≥0∞), ENNReal.div_mul_cancel hk hfin]

theorem dyadic_power_exponent (n : ℕ) (radius gap lambda score : ℝ)
    (radiusPositive : 0 < radius) (gapPositive : 0 < gap)
    (tiltLower : gap / (4 * radius ^ 2) ≤ lambda)
    (tiltUpper : lambda ≤ gap / (2 * radius ^ 2))
    (negativeScore : score ≤ -(n : ℝ) * gap / 2) :
    Real.exp ((n : ℝ) * gap ^ 2 / (16 * radius ^ 2)) ≤ foldTilt n lambda radius score := by
  have hp : 0 < radius ^ 2 := by positivity
  have hl : 0 ≤ lambda := (div_nonneg gapPositive.le (by positivity)).trans tiltLower
  have hu : lambda * radius ^ 2 ≤ gap / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * radius ^ 2 by positivity)).mp tiltUpper
    nlinarith
  have hn : 0 ≤ (n : ℝ) := by positivity
  unfold foldTilt
  apply Real.exp_le_exp.mpr
  calc
    _ = (n : ℝ) * (gap / (4 * radius ^ 2)) * (gap / 4) := by ring
    _ ≤ (n : ℝ) * lambda * (gap / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tiltLower hn) (by positivity)
    _ ≤ (n : ℝ) * lambda * (gap / 2 - lambda * radius ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hl)
    _ = -lambda * (-(n : ℝ) * gap / 2) - (n : ℝ) * lambda ^ 2 * radius ^ 2 / 2 := by ring
    _ ≤ -lambda * score - (n : ℝ) * lambda ^ 2 * radius ^ 2 / 2 :=
      sub_le_sub_right (mul_le_mul_of_nonpos_left negativeScore (neg_nonpos.mpr hl)) _

theorem minimizer_fold_positive (drift step faceLoss pageLoss : ℝ)
    (stepPositive : 0 < step)
    (strongConvexBound : faceLoss - 2 * drift * step + step ^ 2 ≤ pageLoss)
    (meanMinimizes : pageLoss ≤ faceLoss) :
    0 < drift := by
  by_contra! h
  have opposite := mul_nonpos_of_nonpos_of_nonneg h stepPositive.le
  nlinarith [sq_pos_of_ne_zero stepPositive.ne']

/-- The geometric mixture allocates the remaining weight after each finite prefix. -/
theorem mixture_weight_partial_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    field_simp [h₁, h₂]
    ring

theorem tripod_binary_kl_bound (u : ℝ) (uPositive : 0 < u) (uSmall : u ≤ 1 / 4) :
    2 * u * Real.log ((1 + 2 * u) / (1 - 2 * u)) ≤ 16 * u ^ 2 := by
  have hden : 0 < 1 - 2 * u := by linarith
  have hratio : (1 + 2 * u) / (1 - 2 * u) ≤ 1 + 8 * u := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg uPositive.le (sub_nonneg.mpr uSmall)]
  have hpos : 0 < (1 + 2 * u) / (1 - 2 * u) := div_pos (by linarith) hden
  have hlog := Real.log_le_sub_one_of_pos hpos
  calc
    _ ≤ 2 * u * (8 * u) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end HardPolytomy
