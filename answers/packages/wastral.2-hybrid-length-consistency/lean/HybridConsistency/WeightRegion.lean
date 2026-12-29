module

public import HybridConsistency.Weighting

@[expose] public section
namespace HybridConsistency

open scoped BigOperators
open MeasureTheory

/-- Every interior contrast is the exact threshold of a valid reset channel. -/
theorem threshold_quality_realizes (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1) :
    1 / 2 < thresholdQuality tau ∧ thresholdQuality tau < 1 ∧
    0 < channelSlope (thresholdQuality tau) 0 1 ∧
    channelGap (thresholdQuality tau) 0 1 tau = 0 := by
  let r := Real.sqrt (1 + 7 * tau + tau ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 + 7 * tau + tau ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg tau])
  have htp := mul_pos (sub_pos.mpr ht1) (show 0 < 1 + tau by linarith)
  have hrlo : 1 < r := by nlinarith [sq_nonneg tau]
  have hrhi : r < 3 := by nlinarith [htp]
  have hd : 0 < 2 + tau + r := by linarith
  have hpoly : (2 + tau + r) ^ 2 - (4 + 2 * tau) * (2 + tau + r) +
      3 * (1 - tau) = 0 := by nlinarith [hr2]
  have ha : 1 / 2 < thresholdQuality tau := by
    change 1 / 2 < 3 / (2 + tau + r)
    apply (lt_div_iff₀ hd).mpr
    linarith
  have ha1 : thresholdQuality tau < 1 := by
    change 3 / (2 + tau + r) < 1
    apply (div_lt_iff₀ hd).mpr
    linarith
  have ha0 : 0 < thresholdQuality tau := by linarith
  have hC : 0 < channelSlope (thresholdQuality tau) 0 1 := by
    have hp := mul_nonneg ha0.le (sub_nonneg.mpr ha1.le)
    unfold channelSlope
    nlinarith [sq_pos_of_pos ha0]
  refine ⟨ha, ha1, hC, ?_⟩
  change channelGap (3 / (2 + tau + r)) 0 1 tau = 0
  unfold channelGap channelSlope channelIntercept
  field_simp [ne_of_gt hd]
  nlinarith [hpoly]

/-- If a length weight lowers contrast, a literal calibrated channel witnesses strict reversal. -/
theorem lower_contrast_reset_reversal (theta eta : ℝ)
    (he0 : 0 ≤ eta) (het : eta < theta) (ht1 : theta < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 < channelGap a 0 1 theta ∧
      0 < channelGap a 0 0 theta ∧ channelGap a 0 1 eta < 0 := by
  let tau := (eta + theta) / 2
  have ht0 : 0 < tau := by dsimp [tau]; linarith
  have ht1' : tau < 1 := by dsimp [tau]; linarith
  obtain ⟨ha, ha1, hC, hz⟩ := threshold_quality_realizes tau ht0 ht1'
  let a := thresholdQuality tau
  have ha0 : 0 < a := by dsimp [a]; linarith
  have htheta : 0 < channelGap a 0 1 theta := by
    have hp := mul_pos hC (show 0 < theta - tau by dsimp [tau]; linarith)
    change channelGap a 0 1 tau = 0 at hz
    unfold channelGap at hz ⊢
    nlinarith [hp]
  have heta : channelGap a 0 1 eta < 0 := by
    have hp := mul_pos hC (show 0 < tau - eta by dsimp [tau]; linarith)
    change channelGap a 0 1 tau = 0 at hz
    unfold channelGap at hz ⊢
    nlinarith [hp]
  refine ⟨a, ha0.le, ha1.le, htheta, ?_, heta⟩
  have ht : 0 < theta := by linarith
  simpa [channelGap, channelSlope, channelIntercept] using mul_pos (sq_pos_of_pos ha0) ht

/-- Exact characterization of weights which preserve every support-consistent reset channel. -/
theorem reset_preservation_iff (theta eta : ℝ) (_ht0 : 0 < theta)
    (ht1 : theta < 1) (he0 : 0 ≤ eta) :
    ResetPreservation theta eta ↔ theta ≤ eta := by
  constructor
  · intro hpres
    by_contra hn
    have het : eta < theta := lt_of_not_ge hn
    obtain ⟨a, ha, ha1, hs1, hs2, he⟩ := lower_contrast_reset_reversal theta eta he0 het ht1
    let p : Fin 3 → ℝ := ![0, 1, 0]
    have hp : ∀ i, 0 ≤ p i := by intro i; fin_cases i <;> norm_num [p]
    have hsum : ∑ i, p i = 1 := by norm_num [p, Fin.sum_univ_succ]
    have hh := hpres a p ha ha1 hp hsum (by simpa [p] using hs1) (by simpa [p] using hs2)
    have hpos : 0 < channelGap a 0 1 eta := by simpa [p] using hh.1
    linarith
  · intro h a p ha ha1 hp hsum hs1 hs2
    exact ⟨lt_of_lt_of_le hs1 (gap_mono a (p 0) (p 1) theta eta ha ha1 (hp 0) (hp 1) h),
      lt_of_lt_of_le hs2 (gap_mono a (p 0) (p 2) theta eta ha ha1 (hp 0) (hp 2) h)⟩

theorem general_contrast_mixture_preservation {ι : Type*} [Fintype ι]
    (w a p q : ι → ℝ) (theta eta : ℝ) (ht : theta ≤ eta)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hgood : 0 < mixtureGap w a p q theta) :
    0 < mixtureGap w a p q eta := by
  apply lt_of_lt_of_le hgood
  unfold mixtureGap
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (gap_mono (a i) (p i) (q i) theta eta (ha i) (ha1 i) (hp i) (hq i) ht) (hw i))

end HybridConsistency
