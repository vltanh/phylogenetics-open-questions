import CutAnomaly.Main

/- Identical specification, using the original definitions from Main; generated. -/

namespace CutAnomalyChallenge
open CutAnomaly MeasureTheory
open scoped BigOperators ENNReal

theorem fractional_selection_bound {ι : Type*} [Fintype ι]
    (a w : ι → ℝ) (pick : ι → Bool) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hin : ∀ i, pick i = true → t ≤ a i)
    (hout : ∀ i, pick i = false → a i ≤ t)
    (hmass : (∑ i, w i) = ∑ i, indicator pick i) :
    (∑ i, w i * a i) ≤ ∑ i, indicator pick i * a i := by
  exact CutAnomaly.fractional_selection_bound a w pick t hw hin hout hmass

theorem prefix_selection_bound {N : ℕ} (a w : Fin N → ℝ) (k : Fin N)
    (ha : Antitone a) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hmass : (∑ i, w i) = ∑ i, indicator (fun i : Fin N => decide (i < k)) i) :
    (∑ i, w i * a i) ≤
      ∑ i, indicator (fun i : Fin N => decide (i < k)) i * a i := by
  exact CutAnomaly.prefix_selection_bound a w k ha hw hmass

theorem admissible_prefix_bound {N : ℕ} (a : Fin N → ℝ) (k : Fin N)
    (selected : Finset (Fin N)) (ha : Antitone a)
    (hcard : selected.card = k.val) :
    (∑ i ∈ selected, a i) ≤ ∑ i ∈ Finset.Iio k, a i := by
  exact CutAnomaly.admissible_prefix_bound a k selected ha hcard

theorem population_rate_telescope (c : ℝ) (d : ℕ) :
    (∑ j ∈ Finset.range d, (c - 1 - (j : ℝ))) =
      pairRate c - pairRate (c - (d : ℝ)) := by
  exact CutAnomaly.population_rate_telescope c d

theorem forest_rate_telescope {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (d : ι → ℕ) :
    (∑ i, pairRate (c i - (d i : ℝ))) =
      (∑ i, pairRate (c i)) -
      ∑ i, ∑ j ∈ Finset.range (d i), (c i - 1 - (j : ℝ)) := by
  exact CutAnomaly.forest_rate_telescope c d

theorem prefix_hazard_bound {ι : Type*} [Fintype ι]
    (a w : ι → ℝ) (pick : ι → Bool) (t Q : ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hin : ∀ i, pick i = true → t ≤ a i)
    (hout : ∀ i, pick i = false → a i ≤ t)
    (hmass : (∑ i, w i) = ∑ i, indicator pick i) :
    Q - (∑ i, indicator pick i * a i) ≤ Q - ∑ i, w i * a i := by
  exact CutAnomaly.prefix_hazard_bound a w pick t Q hw hin hout hmass

theorem density_domination {ι : Type*} [Fintype ι]
    (validS validG : Prop) (qS qG duration : ι → ℝ)
    (hvalid : validG → validS)
    (hduration : ∀ i, 0 ≤ duration i)
    (hrate : validG → ∀ i, qS i ≤ qG i) :
    pathDensity validG qG duration ≤ pathDensity validS qS duration := by
  exact CutAnomaly.density_domination validS validG qS qG duration hvalid hduration hrate

theorem integrated_density_domination {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) (validS validG : Ω → Prop)
    (qS qG duration : Ω → ι → ℝ)
    (hvalid : ∀ ω, validG ω → validS ω)
    (hduration : ∀ ω i, 0 ≤ duration ω i)
    (hrate : ∀ ω, validG ω → ∀ i, qS ω i ≤ qG ω i) :
    (∫⁻ ω, pathDensity (validG ω) (qG ω) (duration ω) ∂μ) ≤
      ∫⁻ ω, pathDensity (validS ω) (qS ω) (duration ω) ∂μ := by
  exact CutAnomaly.integrated_density_domination μ validS validG qS qG duration hvalid hduration hrate

theorem exclusive_region_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω → ℝ≥0∞) (hg : Measurable g) (hpoint : ∀ ω, g ω + h ω ≤ f ω) :
    (∫⁻ ω, g ω ∂μ) + (∫⁻ ω, h ω ∂μ) ≤ ∫⁻ ω, f ω ∂μ := by
  exact CutAnomaly.exclusive_region_gap μ f g h hg hpoint

theorem adjacent_exchange_gain (C R a b : ℝ)
    (hC : 0 < C) (hab : a < b) (hRb : b < R) :
    C / (R - b) - C / (R - a) =
      C * (b - a) / ((R - a) * (R - b)) ∧
      C / (R - a) < C / (R - b) := by
  exact CutAnomaly.adjacent_exchange_gain C R a b hC hab hRb

theorem short_length_bound (ε : ℝ) (h0 : 0 < ε) (hhalf : ε ≤ 1/2) :
    0 < shortLength ε ∧ shortLength ε ≤ 2 * ε := by
  exact CutAnomaly.short_length_bound ε h0 hhalf

theorem long_completion_budget (e Δ : ℝ) (he : 0 < e) (hΔ : 0 < Δ) :
    e * Real.exp (-longLength e Δ / e) = Δ / 8 := by
  exact CutAnomaly.long_completion_budget e Δ he hΔ

theorem finite_witness_budget (Δ B m ε bad pS pG qS qG : ℝ)
    (hΔ : 0 < Δ) (hB : 0 < B) (hm : 0 < m)
    (hε : ε = Δ / (16 * B * m))
    (hbad : bad ≤ 2 * B * m * ε + Δ / 8)
    (hgap : qG - qS = Δ)
    (hS : pS ≤ qS + bad) (hG : qG - bad ≤ pG) :
    Δ / 2 ≤ pG - pS := by
  exact CutAnomaly.finite_witness_budget Δ B m ε bad pS pG qS qG hΔ hB hm hε hbad hgap hS hG

theorem six_cut_obstruction :
    sixSpecies ∈ rankings 6 ∧ sixRival ∈ rankings 6 ∧
    allLocalMP 6 sixSpecies = true ∧
    cutWord 6 sixSpecies 3 = [1,2,1] ∧ cutPass 6 sixSpecies = false := by
  exact CutAnomaly.six_cut_obstruction

theorem six_exact_probabilities :
    probabilityQ 6 sixSpecies sixSpecies sixParameters =
      275076877716446503617654181951954037 / 10000000000000000000000000000000000000 ∧
    probabilityQ 6 sixSpecies sixRival sixParameters =
      408701375631491463192367091535704037 / 10000000000000000000000000000000000000 ∧
    probabilityQ 6 sixSpecies sixRival sixParameters -
      probabilityQ 6 sixSpecies sixSpecies sixParameters =
      106899598332035967659770327667 / 8000000000000000000000000000000 := by
  exact CutAnomaly.six_exact_probabilities

theorem six_recipe_margin :
    (∀ e : Fin 4, 0 < recipeParameters e ∧ recipeParameters e < 1) ∧
    1/144 ≤ probabilityQ 6 sixSpecies sixRival recipeParameters -
      probabilityQ 6 sixSpecies sixSpecies recipeParameters := by
  exact CutAnomaly.six_recipe_margin

end CutAnomalyChallenge
