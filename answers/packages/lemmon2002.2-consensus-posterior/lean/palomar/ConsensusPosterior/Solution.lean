import ConsensusPosterior.Main

noncomputable section
open scoped BigOperators Topology
open Filter

namespace ConsensusPosteriorChallenge
open ConsensusPosterior

/-- Proposition 2.1; source-reviewed proof draft. -/
theorem good_formula (x : ℝ) :
    goodLikelihood x = (1-x) * (4*x^4 + 3*x^3 + 7*x^2 + x + 1) / 256 := by
  exact ConsensusPosterior.good_formula x

/-- Proposition 2.1; source-reviewed proof draft. -/
theorem bad_formula (x : ℝ) :
    badLikelihood x = (1-x)^2 * (4*x^3 + x^2 + 2*x + 1) / 256 := by
  exact ConsensusPosterior.bad_formula x

/-- Proposition 2.1; source-reviewed proof draft. -/
theorem likelihood_gap (x : ℝ) :
    goodLikelihood x - badLikelihood x = x^2 * (1-x) * (x^2+1) / 32 := by
  exact ConsensusPosterior.likelihood_gap x

/-- Proposition 2.1; source-reviewed proof draft. -/
theorem likelihood_order {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < badLikelihood x ∧ badLikelihood x < goodLikelihood x := by
  exact ConsensusPosterior.likelihood_order hx hx1

/-- Proposition 2.1; source-reviewed proof draft. -/
theorem exact_likelihoods :
    goodLikelihood (1/2) = 31/4096 ∧ badLikelihood (1/2) = 11/4096 := by
  exact ConsensusPosterior.exact_likelihoods 

/-- Proposition 2.2; source-reviewed proof draft. -/
theorem mean_transition_on {l u : ℝ} (hlu : l ≠ u) (a b : Base) :
    meanTransitionOn l u a b = transition ((l+u)/2) a b := by
  exact ConsensusPosterior.mean_transition_on hlu a b

/-- Proposition 2.2; source-reviewed proof draft. -/
theorem raw_box_evidence_eq (l u : ℝ) (s : Fin 4 → Base) :
    rawBoxEvidence l u s = boxEvidence l u s := by
  exact ConsensusPosterior.raw_box_evidence_eq l u s

/-- Proposition 2.2; source-reviewed proof draft. -/
theorem raw_box_eq_pruning {l u : ℝ} (hlu : l ≠ u) (s : Fin 4 → Base) :
    rawBoxEvidence l u s = pruning (fun _ => (l+u)/2) s := by
  exact ConsensusPosterior.raw_box_eq_pruning hlu s

/-- Proposition 2.2; source-reviewed proof draft. -/
theorem raw_evidence_eq (s : Fin 4 → Base) : rawEvidence s = evidence s := by
  exact ConsensusPosterior.raw_evidence_eq s

/-- Proposition 2.2; source-reviewed proof draft. -/
theorem raw_integrated_posterior :
    rawEvidence splitPattern / (rawEvidence splitPattern + 2*rawEvidence crossPattern) = 31/53 := by
  exact ConsensusPosterior.raw_integrated_posterior 

/-- Proposition 2.2; source-reviewed proof draft. -/
theorem posterior_between {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    1/3 < posterior0 x ∧ posterior0 x < 1 := by
  exact ConsensusPosterior.posterior_between hx hx1

/-- Proposition 2.2; source-reviewed proof draft. -/
theorem posterior_saturation_limit :
    Tendsto posterior0 (𝓝[>] (0:ℝ)) (𝓝 (1/3:ℝ)) := by
  exact ConsensusPosterior.posterior_saturation_limit 

/-- Theorem 3.1; source-reviewed proof draft. -/
theorem kernel_sum {n : ℕ} (rate : State n → Fin n → ℝ) (x : State n) :
    ∑ y, kernel rate x y = 1 := by
  exact ConsensusPosterior.kernel_sum rate x

/-- Theorem 3.1; source-reviewed proof draft. -/
theorem kernel_hit_bad {n : ℕ} (rate : State n → Fin n → ℝ)
    (x : State n) (a : Quartet) (ha : a ≠ 0) :
    expect (kernel rate x) (hit a) = hit a x := by
  exact ConsensusPosterior.kernel_hit_bad rate x a ha

/-- Theorem 3.1; source-reviewed proof draft. -/
theorem kernel_drift {n : ℕ} (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1) (δ : ℝ)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i) (x : State n) :
    expect (kernel rate x) unsettled ≤ (1-δ)*unsettled x := by
  exact ConsensusPosterior.kernel_drift rate hr δ hδ x

/-- Theorem 3.1; source-reviewed proof draft. -/
theorem mixed_mass_bound {n : ℕ} (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i)
    (μ : State n → ℝ) (hμ : ∀ x, 0 ≤ μ x) (t : ℕ) :
    0 ≤ expect (evolve rate μ t) mixed ∧
    expect (evolve rate μ t) mixed ≤ (1-δ)^t * expect μ unsettled := by
  exact ConsensusPosterior.mixed_mass_bound rate hr δ hδ1 hδ μ hμ t

/-- Theorem 3.1; source-reviewed proof draft. -/
theorem absorption_limit {n : ℕ} (hn : 0 < n) (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i)
    (μ : State n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) :
    Tendsto (fun t => expect (evolve rate μ t) (hit 0)) atTop
      (𝓝 (1 - expect μ (hit 1) - expect μ (hit 2))) := by
  exact ConsensusPosterior.absorption_limit hn rate hr δ hδ0 hδ1 hδ μ hμ0 hμ1

/-- Corollary 3.2; source-reviewed proof draft. -/
theorem strict_terminal {n : ℕ} (hn : 0 < n)
    (q : Quartet → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (a : Quartet) :
    Tendsto (fun t => expect (evolve strictRate (iid (n:=n) q) t) (hit a)) atTop
      (𝓝 (terminal q n a)) := by
  exact ConsensusPosterior.strict_terminal hn q hq0 hq1 a

/-- Corollary 3.2; source-reviewed proof draft. -/
theorem probability_terminal {n : ℕ} (hn : 0 < n)
    (q : Quartet → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (a : Quartet) :
    Tendsto (fun t => expect (evolve probabilityRate (iid (n:=n) q) t) (hit a)) atTop
      (𝓝 (terminal q n a)) := by
  exact ConsensusPosterior.probability_terminal hn q hq0 hq1 a

/-- Corollary 3.2; source-reviewed proof draft. -/
theorem strict_tail {n : ℕ} (q : Quartet → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (t : ℕ) :
    expect (evolve strictRate (iid (n:=n) q) t) mixed ≤ (n:ℝ)*(1/2)^t := by
  exact ConsensusPosterior.strict_tail q hq0 hq1 t

/-- Proposition 3.3; source-reviewed proof draft. -/
theorem pair_initial_formula : pairInitial = ![(5/9:ℝ), 2/9, 2/9] := by
  exact ConsensusPosterior.pair_initial_formula 

/-- Corollary 3.2; source-reviewed proof draft. -/
theorem population_limit (q : Quartet → ℝ)
    (h1 : 0 ≤ q 1) (h1' : q 1 < 1) (h2 : 0 ≤ q 2) (h2' : q 2 < 1) :
    Tendsto (fun n => terminal q n 0) atTop (𝓝 1) := by
  exact ConsensusPosterior.population_limit q h1 h1' h2 h2'

/-- Theorem 4.1; source-reviewed proof draft. -/
theorem total_variation_limit (q : Quartet → ℝ)
    (h1 : 0 ≤ q 1) (h1' : q 1 < 1) (h2 : 0 ≤ q 2) (h2' : q 2 < 1) :
    Tendsto (fun n => tv3 (terminal q n) exactPosterior) atTop (𝓝 (22/53:ℝ)) := by
  exact ConsensusPosterior.total_variation_limit q h1 h1' h2 h2'

/-- Theorem 4.1; source-reviewed proof draft. -/
theorem finite_error (n : ℕ) (hn : 2 ≤ n) :
    tv3 (terminal pairInitial n) exactPosterior = 22/53 - 2*(2/9:ℝ)^n := by
  exact ConsensusPosterior.finite_error n hn

/-- Theorem 4.1; source-reviewed proof draft. -/
theorem error_increases (n : ℕ) (hn : 2 ≤ n) :
    tv3 (terminal pairInitial n) exactPosterior <
      tv3 (terminal pairInitial (n+1)) exactPosterior := by
  exact ConsensusPosterior.error_increases n hn

/-- Theorem 4.2; source-reviewed proof draft. -/
theorem symmetric_tv_limit (q : Quartet → ℝ)
    (h1 : 0 ≤ q 1) (h1' : q 1 < 1) (h2 : 0 ≤ q 2) (h2' : q 2 < 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n => tv3 (terminal q n) (symmetricPosterior p)) atTop (𝓝 (1-p)) := by
  exact ConsensusPosterior.symmetric_tv_limit q h1 h1' h2 h2' p hp0 hp1

/-- Theorem 4.2; source-reviewed proof draft. -/
theorem saturation_error_limit :
    Tendsto (fun x : ℝ => 1-posterior0 x) (𝓝[>] (0:ℝ)) (𝓝 (2/3:ℝ)) := by
  exact ConsensusPosterior.saturation_error_limit 

end ConsensusPosteriorChallenge
