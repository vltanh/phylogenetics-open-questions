import MDCAnomaly.Main

namespace MDCAnomalyChallenge
open MDCAnomaly

theorem five_taxon_trap :
    strictNniLocal witnessDistribution reference ∧
      meanCost witnessDistribution rival < meanCost witnessDistribution reference := by
  exact MDCAnomaly.five_taxon_trap

theorem quantitative_nni_margin :
    (nniMoves reference).all (fun t => decide
      (1668441817 / 60000000000 ≤
        meanCost witnessDistribution t - meanCost witnessDistribution reference)) = true := by
  exact MDCAnomaly.quantitative_nni_margin

theorem minimum_nni_margin_attained :
    (nniMoves reference).any (fun t => decide
      (meanCost witnessDistribution t - meanCost witnessDistribution reference =
        1668441817 / 60000000000)) = true := by
  exact MDCAnomaly.minimum_nni_margin_attained

theorem nonlocal_improvement :
    meanCost witnessDistribution reference - meanCost witnessDistribution rival = gamma := by
  exact MDCAnomaly.nonlocal_improvement

theorem mixture_margin (a b M d g : ℝ)
    (ha : g ≤ a) (haM : a ≤ M) (hb : -M ≤ b)
    (hd : 0 ≤ d) (hmargin : 2 * M * d < g) :
    0 < (1 - d) * a + d * b := by
  exact MDCAnomaly.mixture_margin a b M d g ha haM hb hd hmargin

theorem padding_error_identity (M K g : ℝ)
    (hM : 0 < M) (hK : 0 < K) :
    2 * M * (K * (g / (4 * M * K))) = g / 2 := by
  exact MDCAnomaly.padding_error_identity M K g hM hK

theorem padding_error_budget (M K g : ℝ)
    (hM : 0 < M) (hK : 0 < K) (hg : 0 < g) :
    0 < g / (4 * M * K) ∧
      2 * M * (K * (g / (4 * M * K))) < g := by
  exact MDCAnomaly.padding_error_budget M K g hM hK hg

end MDCAnomalyChallenge
