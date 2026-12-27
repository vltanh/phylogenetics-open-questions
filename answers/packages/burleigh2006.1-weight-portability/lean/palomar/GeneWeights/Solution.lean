import GeneWeights.Main

open scoped BigOperators Topology
namespace GeneWeightsChallenge
open GeneWeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem observed_formula (r u : ℝ) (t j : Topology) :
    observedProb r u t j = factor r u t j / 3 :=
  GeneWeights.observed_formula r u t j

theorem log_likelihood (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (t : Topology) :
    Real.log (likelihood r u n t) =
      (baseline r u n - Real.log (normalizer n)) +
        score (fun i => logWeight (r i) u) n t :=
  GeneWeights.log_likelihood r hr u hu0 hu1 n t

theorem likelihood_order (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (s t : Topology) :
    likelihood r u n s ≤ likelihood r u n t ↔
      score (fun i => logWeight (r i) u) n s ≤ score (fun i => logWeight (r i) u) n t :=
  GeneWeights.likelihood_order r hr u hu0 hu1 n s t

theorem population_score_gap (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ)
    (t s : Topology) (hst : s ≠ t) :
    expectedScore w r u m t t - expectedScore w r u m t s =
      u * ∑ i, (m i : ℝ)*w i*r i :=
  GeneWeights.population_score_gap w r u m t s hst

theorem population_score_gap_pos (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hu : 0 < u)
    (hex : ∃ i, 0 < m i ∧ 0 < w i ∧ 0 < r i)
    (t s : Topology) (hst : s ≠ t) :
    expectedScore w r u m t s < expectedScore w r u m t t :=
  GeneWeights.population_score_gap_pos w r u m hw hr hu hex t s hst

theorem ratios_from_integer_panels (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : ∀ m n : ℕ, (m : ℝ)*a ≤ n*b ↔ (m : ℝ)*c ≤ n*d) :
    a/b = c/d :=
  GeneWeights.ratios_from_integer_panels a b c d ha hb hc hd h

theorem portability_iff (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hr : Qualities r) :
    Portable w r ↔ UniformInformative w r :=
  GeneWeights.portability_iff w r hw hr

theorem proportional_rigidity_on (a b k lo hi : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hspan : lo < hi)
    (h : ∀ u : ℝ, lo < u → u < hi → logWeight a u = k*logWeight b u) :
    a=b ∧ k=1 :=
  GeneWeights.proportional_rigidity_on a b k lo hi ha0 ha1 hb0 hb1 hlo hhi hspan h

theorem portability_interval_iff (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : Qualities r) (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : hi ≤ 1)
    (hspan : lo < hi) : PortableOn w r lo hi ↔ UniformInformative w r :=
  GeneWeights.portability_interval_iff w r hw hr lo hi hlo hhi hspan

theorem interval_decision_change (r : ι → ℝ) (hr : Qualities r)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hspan : lo < hi)
    (i j : ι) (hri : 0 < r i) (hrj : 0 < r j) (hne : r i ≠ r j) :
    ∃ u v : ℝ, ∃ n : Panel ι, ∃ t : Topology,
      lo < u ∧ u < hi ∧ lo < v ∧ v < hi ∧
      ¬(Winner (likelihood r u n) t ↔ Winner (likelihood r v n) t) :=
  GeneWeights.interval_decision_change r hr lo hi hlo hhi hspan i j hri hrj hne

theorem three_gene_reversal :
    (∀ t : Topology, t ≠ 1 →
      likelihood witnessReliability (1/2) (witnessPanel 1) t <
        likelihood witnessReliability (1/2) (witnessPanel 1) 1) ∧
    (∀ t : Topology, t ≠ 0 →
      likelihood witnessReliability (19/20) (witnessPanel 1) t <
        likelihood witnessReliability (19/20) (witnessPanel 1) 0) :=
  GeneWeights.three_gene_reversal

theorem witness_no_common_weights (w : Fin 3 → ℝ) :
    ¬((∀ t : Topology, Winner (score w (witnessPanel 1)) t ↔
        Winner (likelihood witnessReliability (1/2) (witnessPanel 1)) t) ∧
      (∀ t : Topology, Winner (score w (witnessPanel 1)) t ↔
        Winner (likelihood witnessReliability (19/20) (witnessPanel 1)) t)) :=
  GeneWeights.witness_no_common_weights w

theorem witness_difference (u : ℝ) :
    likelihood witnessReliability u (witnessPanel 1) 0 -
      likelihood witnessReliability u (witnessPanel 1) 1 =
        u*(24*u^2-16*u-5)/900 :=
  GeneWeights.witness_difference u

theorem returning_winner :
    (∀ t : Topology, t ≠ 0 →
      likelihood returningReliability (1/20) (witnessPanel 1) t <
        likelihood returningReliability (1/20) (witnessPanel 1) 0) ∧
    (∀ t : Topology, t ≠ 1 →
      likelihood returningReliability (1/4) (witnessPanel 1) t <
        likelihood returningReliability (1/4) (witnessPanel 1) 1) ∧
    (∀ t : Topology, t ≠ 0 →
      likelihood returningReliability (3/4) (witnessPanel 1) t <
        likelihood returningReliability (3/4) (witnessPanel 1) 0) :=
  GeneWeights.returning_winner

theorem returning_difference (u : ℝ) :
    likelihood returningReliability u (witnessPanel 1) 0 -
      likelihood returningReliability u (witnessPanel 1) 1 =
        u*(648*u^2-400*u+25)/22500 :=
  GeneWeights.returning_difference u

theorem witness_low_posterior (k : ℕ) :
    posterior witnessReliability (1/2) (witnessPanel k) 1 =
      1/(1+(32/35 : ℝ)^k+(16/49 : ℝ)^k) :=
  GeneWeights.witness_low_posterior k

theorem witness_high_posterior (k : ℕ) :
    posterior witnessReliability (19/20) (witnessPanel k) 0 =
      1/(1+(89056/93217 : ℝ)^k+(22103/186434 : ℝ)^k) :=
  GeneWeights.witness_high_posterior k

theorem witness_posterior_bounds (k : ℕ) :
    1-posterior witnessReliability (1/2) (witnessPanel k) 1 ≤ 2*(32/35 : ℝ)^k ∧
    1-posterior witnessReliability (19/20) (witnessPanel k) 0 ≤ 2*(89056/93217 : ℝ)^k :=
  GeneWeights.witness_posterior_bounds k

theorem arbitrarily_decisive (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧
      1-ε < posterior witnessReliability (1/2) (witnessPanel k) 1 ∧
      1-ε < posterior witnessReliability (19/20) (witnessPanel k) 0 :=
  GeneWeights.arbitrarily_decisive ε hε

end GeneWeightsChallenge
