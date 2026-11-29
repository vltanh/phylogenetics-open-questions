import CriticalFitch.Main

/-! Paper-facing statements. Proof drafts are mathematically reviewed but uncompiled. -/

namespace CriticalFitchChallenge

open CriticalFitch

open scoped BigOperators

/-- Lemma 1: exact CFN/Fitch realization and uniform tie-breaking. -/
theorem fitch_message_identity (θ : ℕ → ℝ) (n : ℕ) (t : Cut) :
    law θ n t = lawOfMessage (message θ n t) ∧
      accuracy θ n t = (1 + (message θ n t).d) / 2 := by
  exact ⟨law_eq_message θ n t, accuracy_eq_bias θ n t⟩

/-- Lemma 2: the invariant applies to unequal child messages. -/
theorem fitch_triangle (θ : ℝ) (a b : Message)
    (hlo : (3 / 4 : ℝ) ≤ θ) (hhi : θ ≤ 1)
    (ha : InTriangle a) (hb : InTriangle b) : InTriangle (combine θ a b) := by
  exact combine_invariant θ a b hlo hhi ha hb

/-- Lemma 3: a common lower barrier is propagated. -/
theorem fitch_scalar_bound (θ δ : ℝ) (a b : Message)
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ha : InTriangle a) (hb : InTriangle b) (had : δ ≤ a.d) (hbd : δ ≤ b.d) :
    θ / 3 * δ * (4 - δ) ≤ (combine θ a b).d := by
  exact combine_lower θ δ a b hθ hδ hδ1 ha hb had hbd

/-- Theorem 4: a general nonstationary criterion, uniformly over all cutsets. -/
theorem fitch_barrier (θ δ : ℕ → ℝ) (h : Barrier θ δ) (n : ℕ) (t : Cut) :
    InTriangle (message θ n t) ∧
      δ n ≤ (message θ n t).d ∧ (1 + δ n) / 2 ≤ accuracy θ n t := by
  have hm := barrier_messages θ δ h n t
  exact ⟨hm.1, hm.2, barrier_accuracy θ δ h n t⟩

/-- Proposition 5: the conditional outcome law is a probability distribution. -/
theorem fitch_distribution (θ δ : ℕ → ℝ) (h : Barrier θ δ) (n : ℕ) (t : Cut) :
    (∀ i, 0 ≤ law θ n t i) ∧ (∑ i, law θ n t i) = 1 := by
  rw [law_eq_message]
  exact lawOfMessage_valid _ (barrier_messages θ δ h n t).1

/-- Lemma 6: explicit weights, nondegenerate substitution probabilities, exact barrier. -/
theorem critical_weights (n : ℕ) :
    (3 / 4 : ℝ) ≤ criticalTheta n ∧ criticalTheta n ≤ 75 / 76 ∧
      (1 / 152 : ℝ) ≤ substitutionProbability n ∧ substitutionProbability n ≤ 1 / 8 ∧
      criticalDelta n = criticalTheta n / 3 * criticalDelta (n + 1) *
        (4 - criticalDelta (n + 1)) := by
  exact ⟨theta_lower n, theta_upper n, (probability_bounds n).1,
    (probability_bounds n).2, barrier_identity n⟩

/-- Theorem 7: every finite cutset has root accuracy at least five eighths. -/
theorem critical_reconstruction (t : Cut) : (5 / 8 : ℝ) ≤ accuracy criticalTheta 0 t := by
  have h := barrier_accuracy criticalTheta criticalDelta critical_barrier 0 t
  norm_num [criticalDelta] at h
  exact h

/-- Lemma 8(a): all critical cut masses are at least one. -/
theorem critical_cut_mass (n : ℕ) (t : Cut) :
    1 ≤ cutMass criticalTheta (3 / 2) n t := by
  exact critical_mass n t

/-- Lemma 8(b): every larger parameter has arbitrarily small level-cut masses. -/
theorem large_kappa_vanishing (κ ε : ℝ) (hκ : (3 / 2 : ℝ) < κ) (hε : 0 < ε) :
    ∃ k : ℕ, cutMass criticalTheta κ 0 (levelCut k) < ε := by
  exact above_critical_small_cut κ ε hκ hε

/-- Theorem 9: the weighted branching value is exactly three halves. -/
theorem critical_branching :
    IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound criticalTheta κ} (3 / 2) := by
  exact critical_greatest

/-- Corollary 10: the strict branching condition is not necessary, at equality. -/
theorem critical_counterexample :
    (∀ n, (1 / 152 : ℝ) ≤ substitutionProbability n ∧ substitutionProbability n ≤ 1 / 8) ∧
      IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound criticalTheta κ} (3 / 2) ∧
      ∀ t : Cut, (5 / 8 : ℝ) ≤ accuracy criticalTheta 0 t := by
  exact ⟨probability_bounds, critical_greatest, critical_reconstruction⟩

/-- Theorem 11: a parameter family with accuracy tending to one. -/
theorem near_perfect_family (a : ℕ) (ha : 4 ≤ a) :
    Barrier (familyTheta a) (familyDelta a) ∧
      (0 < (1 - familyTheta a 0) / 2 ∧
        ∀ n, (1 - familyTheta a 0) / 2 ≤ (1 - familyTheta a n) / 2 ∧
          (1 - familyTheta a n) / 2 ≤ (1 / 8 : ℝ)) ∧
      IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound (familyTheta a) κ} (3 / 2) ∧
      ∀ t : Cut, 1 - 3 / (2 * (a : ℝ)) ≤ accuracy (familyTheta a) 0 t := by
  exact ⟨family_barrier a ha, family_noise_bounds a ha, family_branching a ha,
    family_accuracy a ha⟩

/-- Corollary 12: no universal accuracy ceiling below one at the critical value. -/
theorem critical_arbitrary_accuracy (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 4 ≤ a ∧
      (0 < (1 - familyTheta a 0) / 2 ∧
        ∀ n, (1 - familyTheta a 0) / 2 ≤ (1 - familyTheta a n) / 2 ∧
          (1 - familyTheta a n) / 2 ≤ (1 / 8 : ℝ)) ∧
      IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound (familyTheta a) κ} (3 / 2) ∧
      ∀ t : Cut, 1 - ε ≤ accuracy (familyTheta a) 0 t := by
  exact arbitrarily_accurate_critical ε hε

end CriticalFitchChallenge
