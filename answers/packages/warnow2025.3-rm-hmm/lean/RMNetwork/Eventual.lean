module
public import RMNetwork.Recovery
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMLogDet
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical

private lemma tolerance_small {Δ : ℝ} (hd : 0 < Δ) :
    ∀ᶠ L in atTop, 2 * tolerance L < Δ := by
  have h : Tendsto tolerance atTop (nhds 0) := by
    have t : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop (t.comp (tendsto_nat_ceil_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp t)))
  filter_upwards [h.eventually (gt_mem_nhds (half_pos hd))] with L hL
  linarith

private lemma effective_lower {size : ℕ → ℕ} {B L : ℕ}
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B) (hL : 0 < L) :
    (L : ℝ) ≤ B * effectiveCount size L := by
  have pos : 0 < ∑ j ∈ range L, (size j : ℝ)^2 := by
    apply sum_pos
    · intro j _
      have hj : 0 < (size j : ℝ) := by exact_mod_cast (sizes j).1
      positivity
    · exact nonempty_range_iff.mpr hL.ne'
  have lo : (L : ℝ) ≤ siteCount size L := by
    have h : ∑ _j ∈ range L, 1 ≤ ∑ j ∈ range L, size j :=
      sum_le_sum fun j _ => (sizes j).1
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hi : ∑ j ∈ range L, (size j : ℝ)^2 ≤ B * (siteCount size L : ℝ) := by
    rw [siteCount, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (sizes j).2) (by positivity)
  rw [effectiveCount, ← mul_div_assoc, le_div_iff₀ pos]
  exact (mul_le_mul lo hi pos.le (by positivity)).trans_eq (by ring)

private lemma scaled_tolerance (L : ℕ) (hL : 0 < L) :
    (L : ℝ)^2 ≤ (4 * (L : ℝ) * (tolerance L)^2)^4 := by
  let z := (L : ℝ)^((1:ℝ)/4)
  have hz : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast hL) (by norm_num)
  have hz4 : z^4 = (L : ℝ) := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hceil : (⌈z⌉₊ : ℝ) ≤ 2 * z := by
    linarith only [hz, Nat.ceil_lt_add_one (show 0 ≤ z by linarith)]
  have hpos : 0 < (⌈z⌉₊ : ℝ) := lt_of_lt_of_le (by linarith : 0 < z) (Nat.le_ceil z)
  have lower : z^2 ≤ 4 * (L : ℝ) * (tolerance L)^2 := by
    change z^2 ≤ 4 * (L : ℝ) * (1 / (⌈z⌉₊ : ℝ))^2
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    calc
      _ ≤ z^2 * (2*z)^2 := by gcongr
      _ = 4 * (L : ℝ) := by rw [← hz4]; ring
  calc
    _ = (z^2)^4 := by rw [← hz4]; ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) lower 4

private lemma exp_bound (x C L : ℝ) (hx : 0 ≤ x) (hL : 0 < L)
    (h : L^2 ≤ (C*x)^4) :
    Real.exp (-x) ≤ C^4 * 24 * (1 / L^2) := by
  have e := Real.pow_div_factorial_le_exp x hx 4
  norm_num [Nat.factorial] at e
  rw [Real.exp_neg, ← one_div, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hL), one_mul]
  rw [mul_pow] at h
  calc
    _ ≤ _ := h
    _ ≤ C^4 * (24 * Real.exp x) := mul_le_mul_of_nonneg_left (by linarith only [e]) (by positivity)
    _ = _ := by ring

private lemma recovery_tail {size : ℕ → ℕ} {B k L : ℕ}
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B) (alphabet : 2 ≤ k) (hL : 0 < L) :
    Real.exp (-(effectiveCount size L * (tolerance L)^2) / (32 * ((k:ℝ) / (k:ℝ)^(k-1))^2)) ≤
      (4 * (B : ℝ) * (32 * ((k:ℝ) / (k:ℝ)^(k-1))^2))^4 * 24 * (1 / (L : ℝ)^2) := by
  have hk : 1 < (k : ℝ) := by exact_mod_cast alphabet
  have hc : 0 < 32 * ((k:ℝ) / (k:ℝ)^(k-1))^2 := by
    positivity
  rw [neg_div]
  apply exp_bound _ _ _ _ (by positivity)
  · calc
      _ ≤ _ := scaled_tolerance L hL
      _ ≤ (4 * ((B : ℝ) * effectiveCount size L) * (tolerance L)^2)^4 := by
        gcongr
        exact effective_lower sizes hL
      _ = _ := by
        rw [mul_assoc (4 * (B : ℝ)), mul_div_cancel₀ _ hc.ne']
        ring
  · unfold effectiveCount
    positivity

private lemma ae_not_bad {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : ℕ → Set Ω)
    (hs : Summable fun L => (μ (bad L)).toReal) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, ω ∉ bad L := by
  apply ae_eventually_notMem
  have h := ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hs
  simp only [ENNReal.ofReal_toReal (measure_ne_top μ _)] at h
  rw [← h]
  exact ENNReal.ofReal_ne_top

theorem strongImproved
    {Ω Topology : Type*} [MeasurableSpace Ω] {n k B : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ)
    (bias : ∀ᶠ L in atTop, ∀ e i h, |(∫ ω, pooled locus L ω e i h ∂μ) - target e i h| ≤
      tolerance L / (8 * ((k:ℝ) / (k:ℝ)^(k-1)))) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, estimate locus decode L ω = some truth := by
  let bad (L : ℕ) := {ω | estimate locus decode L ω ≠ some truth}
  have hs : Summable fun L => (μ (bad L)).toReal := by
    have hp : Summable (fun L : ℕ => 1 / (L : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    let C := 4 * (B : ℝ) * (32 * ((k:ℝ) / (k:ℝ)^(k-1))^2)
    let A := 2 * (n.choose 2 : ℝ) * (k : ℝ)^2
    apply Summable.of_norm_bounded_eventually_nat ((hp.mul_left (C^4 * 24)).mul_left A)
    filter_upwards [eventually_gt_atTop 0, tolerance_small gap.1, bias] with L hL small hb
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine (improvedRecovery taxa alphabet hL sizes μ locus meas indep target tables key
      sourceKey decode truth decodeCorrect Δ gap small hb).trans ?_
    exact mul_le_mul_of_nonneg_left (recovery_tail sizes alphabet hL) (by positivity)
  simpa [bad] using ae_not_bad μ bad hs

theorem strongRecovery
    {Ω Topology : Type*} [MeasurableSpace Ω] {n k B : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ)
    (bias : ∀ᶠ L in atTop, biasWithin μ locus target L) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, estimate locus decode L ω = some truth := by
  apply strongImproved taxa alphabet sizes μ locus meas indep target tables key sourceKey
    decode truth decodeCorrect Δ gap
  filter_upwards [bias] with L h e i j
  have hk : 1 < (k:ℝ) := by exact_mod_cast alphabet
  apply (h e i j).trans
  unfold tolerance
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (looseConstant alphabet) (by positivity))

end RMLogDet
