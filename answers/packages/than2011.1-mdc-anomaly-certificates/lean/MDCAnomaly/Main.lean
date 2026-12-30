module

public import MDCAnomaly.Defs

@[expose] public section
namespace MDCAnomaly

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem witness_normalized :
    (witnessDistribution.map Prod.snd).sum = 1 := by decide +kernel

theorem witness_nonnegative :
    witnessDistribution.all (fun z => decide (0 ≤ z.2)) = true := by decide +kernel

theorem reference_cost :
    meanCost witnessDistribution reference = 77934128183 / 30000000000 := by decide +kernel

theorem rival_cost :
    meanCost witnessDistribution rival = 155216678183 / 60000000000 := by decide +kernel

theorem rational_nni_gaps :
    (nniMoves reference).map (fun t =>
      meanCost witnessDistribution t - meanCost witnessDistribution reference) =
      [3554088319/4000000000, 3554088319/4000000000,
       4580384957/12000000000, 4580384957/12000000000,
       2917713939/20000000000, 1668441817/60000000000] := by
  rw [reference_cost]
  decide +kernel

theorem quantitative_nni_margin :
    (nniMoves reference).all (fun t => decide
      (1668441817 / 60000000000 ≤
        meanCost witnessDistribution t - meanCost witnessDistribution reference)) = true := by
  have hc : ∀ z ∈ (nniMoves reference).map (fun t =>
      meanCost witnessDistribution t - meanCost witnessDistribution reference),
      1668441817 / 60000000000 ≤ z := by
    rw [rational_nni_gaps]
    decide +kernel
  rw [List.all_eq_true]
  intro t ht
  exact decide_eq_true (hc _ (List.mem_map_of_mem ht))

theorem strict_nni_local :
    strictNniLocal witnessDistribution reference := by
  rw [strictNniLocal, List.all_eq_true]
  intro t ht
  have he := of_decide_eq_true (List.all_eq_true.mp quantitative_nni_margin _ ht)
  apply decide_eq_true
  linarith

theorem minimum_nni_margin_attained :
    (nniMoves reference).any (fun t => decide
      (meanCost witnessDistribution t - meanCost witnessDistribution reference =
        1668441817 / 60000000000)) = true := by
  have he : 1668441817 / 60000000000 ∈ (nniMoves reference).map (fun t =>
      meanCost witnessDistribution t - meanCost witnessDistribution reference) := by
    rw [rational_nni_gaps]
    decide +kernel
  obtain ⟨t, ht, et⟩ := List.mem_map.mp he
  exact List.any_eq_true.mpr ⟨t, ht, decide_eq_true et⟩

theorem nonlocal_improvement :
    meanCost witnessDistribution reference - meanCost witnessDistribution rival = gamma := by
  rw [reference_cost, rival_cost]
  norm_num [gamma]

theorem five_taxon_trap :
    strictNniLocal witnessDistribution reference ∧
      meanCost witnessDistribution rival < meanCost witnessDistribution reference := by
  constructor
  · exact strict_nni_local
  · rw [reference_cost, rival_cost]
    norm_num

theorem gamma_positive : (0 : ℚ) < gamma := by norm_num [gamma]

theorem gamma_below_local_margin :
    gamma < 1668441817 / 60000000000 ∧ gamma < 1 := by norm_num [gamma]

/-- A positive expected-cost gap survives a contaminated gene distribution.
The quantities a and b are its conditional gaps on good and bad events.
This theorem does not assume independence of gene-tree clade indicators. -/
theorem mixture_margin (a b M d g : ℝ)
    (ha : g ≤ a) (haM : a ≤ M) (hb : -M ≤ b)
    (hd : 0 ≤ d) (hmargin : 2 * M * d < g) :
    0 < (1 - d) * a + d * b := by
  have h₁ : 0 ≤ d * (b + M) := mul_nonneg hd (by linarith)
  have h₂ : 0 ≤ d * (M - a) := mul_nonneg hd (by linarith)
  nlinarith

theorem padding_error_identity (M K g : ℝ)
    (hM : 0 < M) (hK : 0 < K) :
    2 * M * (K * (g / (4 * M * K))) = g / 2 := by
  field_simp [ne_of_gt hM, ne_of_gt hK]
  ring

/-- The survival parameter for edges inside a replacement block. -/
theorem padding_error_budget (M K g : ℝ)
    (hM : 0 < M) (hK : 0 < K) (hg : 0 < g) :
    0 < g / (4 * M * K) ∧
      2 * M * (K * (g / (4 * M * K))) < g := by
  constructor
  · positivity
  · rw [padding_error_identity M K g hM hK]
    linarith

end MDCAnomaly
