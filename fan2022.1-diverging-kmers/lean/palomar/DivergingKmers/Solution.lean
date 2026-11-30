import DivergingKmers.Growth

/-! Independent solution wrapper. It does not import the Challenge.
All target types below match the independent Challenge and the source library.
Proof source has been reviewed but not compiled. -/
noncomputable section
open Filter
open scoped Topology BigOperators symmDiff
namespace DivergingKmersChallenge
open DivergingKmers

/-- Lemma 2, endpoint flow identity. -/
theorem spectrum_flow (x : ℕ → Bool) (m h : ℕ) (v : Fin h → Bool) :
    flow (spectrum x m (h + 1)) v =
      (if block x 0 h = v then 1 else 0) -
      (if block x (m - h) h = v then 1 else 0) := by
  exact DivergingKmers.spectrum_flow x m h v

/-- Lemma 2, exact suffix correction. -/
theorem recovered_feature_eq (x : ℕ → Bool) (m h R r : ℕ)
    (hm : h < m) (hR : R ≤ h) (hr : r ≤ R) (t : Fin h → Bool)
    (ht : flow (spectrum x m (h + 1)) t = -1) :
    recoveredLagFeature (spectrum x m (h + 1)) t R r hR hr =
      lagSum x (m - R) r := by
  exact DivergingKmers.recovered_feature_eq x m h R r hm hR hr t ht

/-- Lemma 2, exact overlapping-boundary collision mass. -/
theorem uniform_periodic_mass {a h : ℕ} (ha : 0 < a) :
    eventMass (uniformWordLaw (a + h)) (PeriodicWord a h) = 1 / (2 : ℝ) ^ h := by
  exact DivergingKmers.uniform_periodic_mass ha

/-- Section 3, Walsh-character moment from the actual iid law. -/
theorem iid_character_moment {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (F G : Finset I) :
    expect (pairIID ρ hρ0 hρ1)
      (fun z => character F (fun i => (z i).1) * character G (fun i => (z i).2)) =
      if F = G then ρ ^ F.card else 0 := by
  exact DivergingKmers.iid_character_moment ρ hρ0 hρ1 F G

/-- Lemma 3, equal-lag four-edge classification. -/
theorem edge_match_same (r i p j u : ℕ) (hr : 0 < r) :
    edgeMatch i r p r j u ↔
      (i = p ∧ j = u) ∨ (i = j ∧ p = u) ∨ (i = u ∧ p = j) := by
  exact DivergingKmers.edge_match_same r i p j u hr

/-- Lemma 3, unequal-lag four-edge classification. -/
theorem edge_match_distinct (r s i p j u : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    edgeMatch i r p s j u ↔
      (i = j ∧ p = u) ∨
      (i = p ∧ j = i+s ∧ u = i+r) ∨
      (p = i+r ∧ j = i+s ∧ u = i) ∨
      (i = p+s ∧ j = p ∧ u = p+r) ∨
      (i+r = p+s ∧ j+s = i ∧ u+r = p ∧ j = u) := by
  exact DivergingKmers.edge_match_distinct r s i p j u hr hs hrs

/-- Lemma 4, exact finite statistic mean. -/
theorem actual_mean (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) :
    expect (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      actualAverage = ρ^2 := by
  exact DivergingKmers.actual_mean ρ hρ0 hρ1 L R hL hR

/-- Lemma 4, actual iid mean-square and polynomial identity. -/
theorem actual_mean_square_identity (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) :
    expect (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z => (actualAverage z - ρ^2)^2) = averagedVariancePolynomial ρ L R := by
  exact DivergingKmers.actual_mean_square_identity ρ hρ0 hρ1 L R hL hR

/-- Lemma 4, actual finite iid mean-square bound. -/
theorem actual_mean_square_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) :
    expect (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z => (actualAverage z - ρ^2)^2) ≤ 3/(R : ℝ) + 4/(L : ℝ) := by
  exact DivergingKmers.actual_mean_square_bound ρ hρ0 hρ1 L R hL hR

/-- Theorem 1 proof, count-only pair estimator risk. -/
theorem decoded_pair_risk (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R h : ℕ) (hL : 0 < L) (hRpos : 0 < R) (hR : R ≤ h)
    (hm : h < L + R) (ε : ℝ) (hε : 0 < ε) :
    eventMass (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z =>
        (boundaryCollision (fun i => (z i).1) h ∨
          boundaryCollision (fun i => (z i).2) h) ∨
        ε ≤ |max 0 (min 1 (decodedPair hR z)) - ρ^2|) ≤
      2 / (2 : ℝ)^h + (3/(R : ℝ) + 4/(L : ℝ)) / ε^2 := by
  exact DivergingKmers.decoded_pair_risk ρ hρ0 hρ1 L R h hL hRpos hR hm ε hε

/-- Lemma 2, count-observable abstention exactly equals boundary collision. -/
theorem boundaryCollision_iff_no_negative_flow {m : ℕ} (x : Fin m → Bool) (h : ℕ) :
    boundaryCollision x h ↔ ¬∃ v : Fin h → Bool, flow (wordSpectrum x h) v = -1 := by
  exact DivergingKmers.boundaryCollision_iff_no_negative_flow x h

/-- Theorem 1, admissibility of the explicit lag selectors. -/
theorem selected_parameters (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) (hsmall : h < m) :
    0 < selectedL m h ∧ 0 < selectedR m h ∧ selectedR m h ≤ h ∧
      selectedL m h + selectedR m h = m ∧ h < selectedL m h + selectedR m h := by
  exact DivergingKmers.selected_parameters m h hm hh hsmall

/-- Theorem 1, complete simultaneous count-only bound with min 1. -/
theorem simultaneous_nleaf_risk_clipped {Ω : Type*} [Fintype Ω]
    (n L R h : ℕ) (hL : 0 < L) (hRpos : 0 < R) (hR : R ≤ h) (hm : h < L + R)
    (Q : FiniteLaw Ω) (sample : Fin n → Ω → Fin (L + R) → Bool)
    (ρ : PairIndex n → ℝ) (hρ0 : ∀ p, 0 ≤ ρ p) (hρ1 : ∀ p, ρ p ≤ 1)
    (hleaf : ∀ v, pushLaw Q (sample v) = uniformWordLaw (L + R))
    (hpair : ∀ p, pushLaw Q (jointPair sample lowerEndpoint upperEndpoint p) =
      pairIID (I := Fin (L + R)) (ρ p) (by linarith [hρ0 p]) (hρ1 p))
    (ε : ℝ) (hε : 0 < ε) :
    eventMass Q (familyFailure sample lowerEndpoint upperEndpoint ρ hR ε) ≤
      min 1 ((n : ℝ) / (2 : ℝ)^h +
        (n.choose 2 : ℝ) * (3/(R : ℝ) + 4/(L : ℝ)) / ε^2) := by
  exact DivergingKmers.simultaneous_nleaf_risk_clipped n L R h hL hRpos hR hm Q sample ρ hρ0 hρ1 hleaf hpair ε hε

/-- Corollary 5, exact displayed budget vanishes for arbitrary k divergence. -/
theorem riskBudget_tendsto_zero (n : ℕ) (ε : ℝ) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun m => riskBudget n m (k m) ε) atTop (𝓝 0) := by
  exact DivergingKmers.riskBudget_tendsto_zero n ε k hk

/-- Corollary 5, actual simultaneous correlation consistency. -/
theorem simultaneous_consistency {Ω : ℕ → Type*} [∀ t, Fintype (Ω t)]
    (n : ℕ) (h R L : ℕ → ℕ)
    (hh : Tendsto h atTop atTop) (hRt : Tendsto R atTop atTop)
    (hLt : Tendsto L atTop atTop)
    (hL : ∀ t, 0 < L t) (hRpos : ∀ t, 0 < R t)
    (hR : ∀ t, R t ≤ h t) (hm : ∀ t, h t < L t + R t)
    (Q : ∀ t, FiniteLaw (Ω t))
    (sample : ∀ t, Fin n → Ω t → Fin (L t + R t) → Bool)
    (ρ : ℕ → PairIndex n → ℝ)
    (hρ0 : ∀ t p, 0 ≤ ρ t p) (hρ1 : ∀ t p, ρ t p ≤ 1)
    (hleaf : ∀ t v, pushLaw (Q t) (sample t v) = uniformWordLaw (L t + R t))
    (hpair : ∀ t p, pushLaw (Q t)
        (jointPair (sample t) lowerEndpoint upperEndpoint p) =
      pairIID (I := Fin (L t + R t)) (ρ t p) (by linarith [hρ0 t p]) (hρ1 t p))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun t => eventMass (Q t)
      (familyFailure (sample t) lowerEndpoint upperEndpoint (ρ t) (hR t) ε))
      atTop (𝓝 0) := by
  exact DivergingKmers.simultaneous_consistency n h R L hh hRt hLt hL hRpos hR hm Q sample ρ hρ0 hρ1 hleaf hpair ε hε

end DivergingKmersChallenge
