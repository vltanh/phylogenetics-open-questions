import LikelihoodGap.Defs

noncomputable section
namespace LikelihoodGap

-- BEGIN TARGET threshold_comparison
theorem threshold_comparison :
    (571 : ℝ) / 570 < ordinaryThreshold ∧
    ordinaryThreshold < (359 : ℝ) / 358 ∧
    (359 : ℝ) / 358 < modifiedThreshold ∧
    modifiedThreshold = 1 + 1 / 249 ∧
    ordinaryThreshold = 1 + 5 / 1946 := by
  norm_num [modifiedThreshold, ordinaryThreshold]
-- END TARGET threshold_comparison

-- BEGIN TARGET quartic_threshold
theorem quartic_threshold (q : ℝ) (hq : 1 ≤ q) (hR : q < modifiedThreshold) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ h : ℝ, h ≤ 217 / 10 → q * quarticYes h ε < quarticNo h ε := by
  have hd : 0 < 250 - 249 * q := by
    unfold modifiedThreshold at hR
    linarith
  have hden : 0 < 4 * (q + 1) := by linarith
  let ε : ℝ := (250 - 249 * q) / (4 * (q + 1))
  have hε : 0 < ε := div_pos hd hden
  have heq : ε * (4 * (q + 1)) = 250 - 249 * q := by
    dsimp [ε]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  refine ⟨ε, hε, ?_⟩
  intro h hh
  have hp : 0 ≤ (q - 1) * (217 / 10 - h) :=
    mul_nonneg (by linarith) (by linarith)
  unfold quarticYes quarticNo
  nlinarith
-- END TARGET quartic_threshold

-- BEGIN TARGET cubic_threshold
theorem cubic_threshold (q : ℝ) (hq : 1 ≤ q) (hR : q < ordinaryThreshold) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ h : ℝ, h ≤ 202 / 5 → q * cubicYes h ε < cubicNo h ε := by
  have hd : 0 < 1951 - 1946 * q := by
    unfold ordinaryThreshold at hR
    linarith
  have hden : 0 < 20 * (q + 1) := by linarith
  let ε : ℝ := (1951 - 1946 * q) / (20 * (q + 1))
  have hε : 0 < ε := div_pos hd hden
  have heq : ε * (20 * (q + 1)) = 1951 - 1946 * q := by
    dsimp [ε]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  refine ⟨ε, hε, ?_⟩
  intro h hh
  have hp : 0 ≤ (q - 1) * (202 / 5 - h) :=
    mul_nonneg (by linarith) (by linarith)
  unfold cubicYes cubicNo
  nlinarith
-- END TARGET cubic_threshold

-- BEGIN TARGET robust_gap_tolerance
theorem robust_gap_tolerance (q A B : ℝ) (hq : 0 ≤ q) (hgap : q * A < B) :
    ∃ t : ℝ, 0 < t ∧ q * (A + t) < B - t := by
  have hden : 0 < 2 * (q + 1) := by linarith
  let t : ℝ := (B - q * A) / (2 * (q + 1))
  have ht : 0 < t := div_pos (by linarith) hden
  have heq : t * (2 * (q + 1)) = B - q * A := by
    dsimp [t]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  refine ⟨t, ht, ?_⟩
  nlinarith
-- END TARGET robust_gap_tolerance

-- BEGIN TARGET robust_cost_separation
theorem robust_cost_separation (q A B t scale yesCost noCost : ℝ)
    (hq : 0 ≤ q) (hs : 0 < scale) (hgap : q * (A + t) < B - t)
    (hy : yesCost ≤ (A + t) * scale) (hn : (B - t) * scale ≤ noCost) :
    q * yesCost < noCost := by
  calc
    q * yesCost ≤ q * ((A + t) * scale) := mul_le_mul_of_nonneg_left hy hq
    _ = (q * (A + t)) * scale := by ring
    _ < (B - t) * scale := mul_lt_mul_of_pos_right hgap hs
    _ ≤ noCost := hn
-- END TARGET robust_cost_separation

-- BEGIN TARGET roch_slack
theorem roch_slack (q r : ℝ) (hq : 1 ≤ q) (hqr : q < r) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 5 ∧ q * (1 + 2 * η) / (1 - 5 * η) < r := by
  have hr : 0 < r := by linarith
  have hden : 0 < 2 * (2 * q + 5 * r) := by linarith
  let η : ℝ := (r - q) / (2 * (2 * q + 5 * r))
  have hη : 0 < η := div_pos (by linarith) hden
  have heq : η * (2 * (2 * q + 5 * r)) = r - q := by
    dsimp [η]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hsmall : η < 1 / 5 := by
    apply (div_lt_iff₀ hden).2
    linarith
  have hpos : 0 < 1 - 5 * η := by linarith
  refine ⟨η, hη, hsmall, (div_lt_iff₀ hpos).2 ?_⟩
  nlinarith
-- END TARGET roch_slack

-- BEGIN TARGET transfer_hardness
theorem transfer_hardness (source target : ℝ → Prop) (R : ℝ)
    (hard : HardBelow source R) (transfer : ApproxTransfer source target) :
    HardBelow target R := by
  intro q hq hqR htarget
  let r : ℝ := (q + R) / 2
  have hqr : q < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  exact hard r (lt_trans hq hqr) hrR (transfer q r hq hqr htarget)
-- END TARGET transfer_hardness

-- BEGIN TARGET root_normalization
theorem root_normalization (k : ℕ) (P : ℝ) (hP : 0 < P) :
    -Real.log P = -Real.log ((2 : ℝ) ^ k * P) + (k : ℝ) * Real.log 2 := by
  rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (ne_of_gt hP), Real.log_pow]
  ring
-- END TARGET root_normalization

-- BEGIN TARGET common_offset_collapse
theorem common_offset_collapse (A B z q : ℝ) (hA : 0 < A) (hz : 0 ≤ z)
    (hgap : B - q * A < (q - 1) * z) :
    (B + z) / (A + z) < q := by
  apply (div_lt_iff₀ (show 0 < A + z by linarith)).2
  nlinarith
-- END TARGET common_offset_collapse

end LikelihoodGap
