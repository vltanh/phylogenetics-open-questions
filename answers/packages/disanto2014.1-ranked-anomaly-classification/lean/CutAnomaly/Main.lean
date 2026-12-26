import CutAnomaly.Defs

namespace CutAnomaly
open scoped BigOperators ENNReal
open MeasureTheory

/-- Fractional strengthening of the largest-token selection inequality. -/
theorem fractional_selection_bound {ι : Type*} [Fintype ι]
    (a w : ι → ℝ) (pick : ι → Bool) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hin : ∀ i, pick i = true → t ≤ a i)
    (hout : ∀ i, pick i = false → a i ≤ t)
    (hmass : (∑ i, w i) = ∑ i, indicator pick i) :
    (∑ i, w i * a i) ≤ ∑ i, indicator pick i * a i := by
  have hpoint (i : ι) : w i * a i ≤
      indicator pick i * a i + t * (w i - indicator pick i) := by
    cases h : pick i with
    | false =>
      have hp := mul_nonpos_of_nonneg_of_nonpos (hw i).1
        (sub_nonpos.mpr (hout i h))
      simp [indicator, h]
      nlinarith
    | true =>
      have hp := mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hw i).2) (sub_nonneg.mpr (hin i h))
      simp [indicator, h]
      nlinarith
  have hs := Finset.sum_le_sum (fun i (_hi : i ∈ (Finset.univ : Finset ι)) => hpoint i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hmass] at hs
  simpa using hs

/-- An arbitrary fractional selection of the same mass is dominated by a sorted prefix. -/
theorem prefix_selection_bound {N : ℕ} (a w : Fin N → ℝ) (k : Fin N)
    (ha : Antitone a) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hmass : (∑ i, w i) = ∑ i, indicator (fun i : Fin N => decide (i < k)) i) :
    (∑ i, w i * a i) ≤
      ∑ i, indicator (fun i : Fin N => decide (i < k)) i * a i := by
  apply fractional_selection_bound a w (fun i => decide (i < k)) (a k) hw
  · intro i hi
    have hik : i < k := of_decide_eq_true hi
    exact ha (le_of_lt hik)
  · intro i hi
    have hik : ¬i < k := of_decide_eq_false hi
    exact ha (le_of_not_gt hik)
  · exact hmass

/-- Any distinct-token prefix is dominated by the matching sorted prefix. -/
theorem admissible_prefix_bound {N : ℕ} (a : Fin N → ℝ) (k : Fin N)
    (selected : Finset (Fin N)) (ha : Antitone a)
    (hcard : selected.card = k.val) :
    (∑ i ∈ selected, a i) ≤ ∑ i ∈ Finset.Iio k, a i := by
  let pick : Fin N → Bool := fun i => decide (i ∈ Finset.Iio k)
  let w : Fin N → ℝ := fun i => if i ∈ selected then 1 else 0
  have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := by
    intro i
    simp only [w]
    split_ifs <;> norm_num
  have hin : ∀ i, pick i = true → a k ≤ a i := by
    intro i hi
    have hmem : i ∈ Finset.Iio k := of_decide_eq_true hi
    exact ha (le_of_lt (Finset.mem_Iio.mp hmem))
  have hout : ∀ i, pick i = false → a i ≤ a k := by
    intro i hi
    have hmem : i ∉ Finset.Iio k := of_decide_eq_false hi
    have hnot : ¬i < k := by simpa using hmem
    exact ha (le_of_not_gt hnot)
  have hprefix : Finset.univ.filter (· < k) = Finset.Iio k := by
    ext i
    simp
  have hmass : (∑ i, w i) = ∑ i, indicator pick i := by
    simp [w, indicator, pick, hcard, hprefix]
  have h := fractional_selection_bound a w pick (a k) hw hin hout hmass
  simpa [w, indicator, pick, ite_mul, ← Finset.sum_filter, hprefix] using h

/-- The token sum is exactly the loss in the pair-merger hazard. -/
theorem population_rate_telescope (c : ℝ) (d : ℕ) :
    (∑ j ∈ Finset.range d, (c - 1 - (j : ℝ))) =
      pairRate c - pairRate (c - (d : ℝ)) := by
  induction d with
  | zero => simp [pairRate]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    unfold pairRate
    ring

/-- The same identity for an arbitrary finite family of populations. -/
theorem forest_rate_telescope {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (d : ι → ℕ) :
    (∑ i, pairRate (c i - (d i : ℝ))) =
      (∑ i, pairRate (c i)) -
      ∑ i, ∑ j ∈ Finset.range (d i), (c i - 1 - (j : ℝ)) := by
  simp_rw [population_rate_telescope]
  rw [Finset.sum_sub_distrib]
  ring

/-- Combining the token-selection certificate with the hazard definition. -/
theorem prefix_hazard_bound {ι : Type*} [Fintype ι]
    (a w : ι → ℝ) (pick : ι → Bool) (t Q : ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hin : ∀ i, pick i = true → t ≤ a i)
    (hout : ∀ i, pick i = false → a i ≤ t)
    (hmass : (∑ i, w i) = ∑ i, indicator pick i) :
    Q - (∑ i, indicator pick i * a i) ≤ Q - ∑ i, w i * a i := by
  have h := fractional_selection_bound a w pick t hw hin hout hmass
  linarith

/-- Pointwise domination of specified-pair exponential path densities. -/
theorem density_domination {ι : Type*} [Fintype ι]
    (validS validG : Prop) (qS qG duration : ι → ℝ)
    (hvalid : validG → validS)
    (hduration : ∀ i, 0 ≤ duration i)
    (hrate : validG → ∀ i, qS i ≤ qG i) :
    pathDensity validG qG duration ≤ pathDensity validS qS duration := by
  classical
  by_cases hg : validG
  · have hs : validS := hvalid hg
    simp only [pathDensity, hg, hs, ↓reduceIte]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hsum : weightedHazard qS duration ≤ weightedHazard qG duration := by
      unfold weightedHazard
      apply Finset.sum_le_sum
      intro i _hi
      exact mul_le_mul_of_nonneg_right (hrate hg i) (hduration i)
    linarith
  · simp [pathDensity, hg]

/-- No integrability assumptions are hidden: monotonicity holds for lower integrals. -/
theorem integrated_density_domination {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) (validS validG : Ω → Prop)
    (qS qG duration : Ω → ι → ℝ)
    (hvalid : ∀ ω, validG ω → validS ω)
    (hduration : ∀ ω i, 0 ≤ duration ω i)
    (hrate : ∀ ω, validG ω → ∀ i, qS ω i ≤ qG ω i) :
    (∫⁻ ω, pathDensity (validG ω) (qG ω) (duration ω) ∂μ) ≤
      ∫⁻ ω, pathDensity (validS ω) (qS ω) (duration ω) ∂μ := by
  apply lintegral_mono
  intro ω
  exact density_domination _ _ _ _ _ (hvalid ω) (hduration ω) (hrate ω)

/-- An exclusive positive-density region supplies an additive probability gap. -/
theorem exclusive_region_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω → ℝ≥0∞) (hg : Measurable g) (hpoint : ∀ ω, g ω + h ω ≤ f ω) :
    (∫⁻ ω, g ω ∂μ) + (∫⁻ ω, h ω ∂μ) ≤ ∫⁻ ω, f ω ∂μ := by
  rw [← lintegral_add_left hg h]
  exact lintegral_mono hpoint

/-- Exact local improvement produced by exchanging an increasing pair of decrements. -/
theorem adjacent_exchange_gain (C R a b : ℝ)
    (hC : 0 < C) (hab : a < b) (hRb : b < R) :
    C / (R - b) - C / (R - a) =
      C * (b - a) / ((R - a) * (R - b)) ∧
      C / (R - a) < C / (R - b) := by
  have hRa : 0 < R - a := by linarith
  have hRb' : 0 < R - b := by linarith
  constructor
  · field_simp [ne_of_gt hRa, ne_of_gt hRb']
    <;> ring
  · apply (div_lt_div_iff₀ hRa hRb').2
    nlinarith

/-- Elementary logarithmic control used by the explicit short intervals. -/
theorem short_length_bound (ε : ℝ) (h0 : 0 < ε) (hhalf : ε ≤ 1/2) :
    0 < shortLength ε ∧ shortLength ε ≤ 2 * ε := by
  have hd : 0 < 1 - ε := by linarith
  have hne : 1 - ε ≠ 0 := ne_of_gt hd
  have hi : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    apply (inv_le_iff_one_le_mul₀ hd).2
    have hp : 0 ≤ ε * (1 - 2 * ε) :=
      mul_nonneg (le_of_lt h0) (by linarith)
    nlinarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv] at hl
  constructor
  · unfold shortLength
    have hlog : Real.log (1 - ε) < 0 := Real.log_neg hd (by linarith)
    linarith
  · unfold shortLength
    linarith

/-- The long-interval union-bound term is exactly one eighth of the limiting gap. -/
theorem long_completion_budget (e Δ : ℝ) (he : 0 < e) (hΔ : 0 < Δ) :
    e * Real.exp (-longLength e Δ / e) = Δ / 8 := by
  have he0 : e ≠ 0 := ne_of_gt he
  have hratio : 0 < Δ / (8 * e) := div_pos hΔ (by positivity)
  have heq : -longLength e Δ / e = Real.log (Δ / (8 * e)) := by
    unfold longLength
    field_simp [he0]
    <;> ring
  rw [heq, Real.exp_log hratio]
  field_simp [he0]
  <;> ring

/-- Explicit finite perturbations preserve at least half the strict boundary gap. -/
theorem finite_witness_budget (Δ B m ε bad pS pG qS qG : ℝ)
    (hΔ : 0 < Δ) (hB : 0 < B) (hm : 0 < m)
    (hε : ε = Δ / (16 * B * m))
    (hbad : bad ≤ 2 * B * m * ε + Δ / 8)
    (hgap : qG - qS = Δ)
    (hS : pS ≤ qS + bad) (hG : qG - bad ≤ pG) :
    Δ / 2 ≤ pG - pS := by
  have hb : 2 * B * m * ε = Δ / 8 := by
    rw [hε]
    field_simp [ne_of_gt hB, ne_of_gt hm]
    <;> ring
  rw [hb] at hbad
  linarith

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Literal six-taxon example invisible to every sibling-only MP test. -/
theorem six_cut_obstruction :
    sixSpecies ∈ rankings 6 ∧ sixRival ∈ rankings 6 ∧
    allLocalMP 6 sixSpecies = true ∧
    cutWord 6 sixSpecies 3 = [1,2,1] ∧ cutPass 6 sixSpecies = false := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The exact finite MSC recurrence, not an assumed table, supplies the witness. -/
theorem six_exact_probabilities :
    probabilityQ 6 sixSpecies sixSpecies sixParameters =
      275076877716446503617654181951954037 / 10000000000000000000000000000000000000 ∧
    probabilityQ 6 sixSpecies sixRival sixParameters =
      408701375631491463192367091535704037 / 10000000000000000000000000000000000000 ∧
    probabilityQ 6 sixSpecies sixRival sixParameters -
      probabilityQ 6 sixSpecies sixSpecies sixParameters =
      106899598332035967659770327667 / 8000000000000000000000000000000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The general constructive recipe is checked independently at this example. -/
theorem six_recipe_margin :
    (∀ e : Fin 4, 0 < recipeParameters e ∧ recipeParameters e < 1) ∧
    1/144 ≤ probabilityQ 6 sixSpecies sixRival recipeParameters -
      probabilityQ 6 sixSpecies sixSpecies recipeParameters := by
  decide +kernel

end CutAnomaly
