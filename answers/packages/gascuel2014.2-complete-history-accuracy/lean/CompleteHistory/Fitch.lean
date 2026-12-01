import CompleteHistory.Defs

namespace CompleteHistory
open scoped BigOperators
noncomputable section

theorem leaves_positive (T : Tree) : 1 ≤ leaves T := by
  induction T with
  | leaf => simp [leaves]
  | fork l r il ir => simp only [leaves]; omega

theorem edgeCount_eq (T : Tree) : edgeCount T = 2 * (leaves T - 1) := by
  induction T with
  | leaf => simp [edgeCount, leaves]
  | fork l r il ir =>
      have hl := leaves_positive l
      have hr := leaves_positive r
      simp only [edgeCount, leaves, il, ir]
      omega

theorem choose_permits (S : RootSet) (b : Bool) : permits S (chooseRoot S b) := by
  cases S <;> cases b <;> decide

theorem choose_difference (S : RootSet) (b : Bool) :
    different b (chooseRoot S b) = outside S b := by
  cases S <;> cases b <;> decide

theorem outside_transport (S : RootSet) (a b : Bool) :
    outside S a ≤ outside S b + different a b := by
  cases S <;> cases a <;> cases b <;> decide

theorem join_lower (S U : RootSet) (b : Bool) :
    joinCost S U + outside (joinRoot S U) b ≤ outside S b + outside U b := by
  cases S <;> cases U <;> cases b <;> decide

theorem join_attains (S U : RootSet) (b : Bool) (h : permits (joinRoot S U) b) :
    outside S b + outside U b = joinCost S U := by
  cases S <;> cases U <;> cases b <;> simp_all [permits, joinRoot, joinCost, outside]

/-- A lower bound for every actual compatible assignment, not an optimality premise. -/
theorem fitch_lower (T : Tree) (o : Obs T) (h : Ext T) :
    fitchScore T o + outside (fitchSet T o) (rootState T o h) ≤ changes T o h := by
  induction T generalizing o h with
  | leaf => cases o <;> simp [fitchScore, fitchSet, rootState, changes, outside, permits]
  | fork l r il ir =>
      have hl := il o.1 h.2.1
      have hr := ir o.2 h.2.2
      have tl := outside_transport (fitchSet l o.1) h.1 (rootState l o.1 h.2.1)
      have tr := outside_transport (fitchSet r o.2) h.1 (rootState r o.2 h.2.2)
      have hj := join_lower (fitchSet l o.1) (fitchSet r o.2) h.1
      change fitchScore l o.1 + fitchScore r o.2 +
          joinCost (fitchSet l o.1) (fitchSet r o.2) +
          outside (joinRoot (fitchSet l o.1) (fitchSet r o.2)) h.1 ≤
        changes l o.1 h.2.1 + changes r o.2 h.2.2 +
          different h.1 (rootState l o.1 h.2.1) +
          different h.1 (rootState r o.2 h.2.2)
      omega

/-- Every state in the bottom-up Fitch set occurs in an actual minimum extension. -/
theorem fitch_attains (T : Tree) (o : Obs T) (b : Bool) (hb : permits (fitchSet T o) b) :
    ∃ h : Ext T, rootState T o h = b ∧ changes T o h = fitchScore T o := by
  induction T generalizing o b with
  | leaf =>
      cases o <;> cases b <;> simp_all [fitchSet, permits, rootState, changes, fitchScore]
  | fork l r il ir =>
      obtain ⟨hl, hlroot, hlscore⟩ := il o.1 (chooseRoot (fitchSet l o.1) b)
        (choose_permits (fitchSet l o.1) b)
      obtain ⟨hr, hrroot, hrscore⟩ := ir o.2 (chooseRoot (fitchSet r o.2) b)
        (choose_permits (fitchSet r o.2) b)
      refine ⟨(b, hl, hr), rfl, ?_⟩
      have hj := join_attains (fitchSet l o.1) (fitchSet r o.2) b hb
      simp only [changes, fitchScore, hlroot, hrroot, hlscore, hrscore, choose_difference]
      omega

theorem fitch_optimal (T : Tree) (o : Obs T) :
    (∀ h : Ext T, fitchScore T o ≤ changes T o h) ∧
    ∃ h : Ext T, changes T o h = fitchScore T o := by
  constructor
  · intro h
    exact le_trans (Nat.le_add_right _ _) (fitch_lower T o h)
  · obtain ⟨h, _, hh⟩ := fitch_attains T o (chooseRoot (fitchSet T o) false)
      (choose_permits (fitchSet T o) false)
    exact ⟨h, hh⟩

theorem edgeWeight_factor (p : ℝ) (hp : 1 - p ≠ 0) (a b : Bool) :
    edgeWeight p a b = (1 - p) * (p / (1 - p)) ^ different a b := by
  by_cases h : a = b
  · simp [edgeWeight, different, h]
  · simp only [edgeWeight, different, if_neg h, pow_one]
    field_simp [hp] <;> ring

theorem rawMass_factor (p : ℝ) (hp : 1 - p ≠ 0) (T : Tree) (o : Obs T) (h : Ext T) :
    rawMass p T o h = (1 - p) ^ edgeCount T * (p / (1 - p)) ^ changes T o h := by
  induction T generalizing o h with
  | leaf => simp [rawMass, edgeCount, changes]
  | fork l r il ir =>
      simp only [rawMass, edgeCount, changes, il o.1 h.2.1, ir o.2 h.2.2,
        edgeWeight_factor p hp, pow_add, pow_two]
      ring

theorem pointwise_map (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (o : Obs T) :
    (∀ h : Ext T, jointMass p T o h ≤ scoreMass p T o) ∧
    ∃ h : Ext T, jointMass p T o h = scoreMass p T o := by
  have hq : 0 < 1 - p := by linarith
  have ht0 : 0 ≤ p / (1 - p) := div_nonneg hp0 hq.le
  have ht1 : p / (1 - p) ≤ 1 := (div_le_one hq).2 (by linarith)
  have hscale : 0 ≤ (1 - p) ^ edgeCount T / 2 := by positivity
  constructor
  · intro h
    have hm := (fitch_optimal T o).1 h
    have hw := pow_le_pow_of_le_one ht0 ht1 hm
    have hb := mul_le_mul_of_nonneg_left hw hscale
    simpa only [jointMass, rawMass_factor p (ne_of_gt hq), scoreMass,
      mul_div_assoc, div_mul_eq_mul_div] using hb
  · obtain ⟨h, hh⟩ := (fitch_optimal T o).2
    refine ⟨h, ?_⟩
    rw [jointMass, rawMass_factor p (ne_of_gt hq), hh, scoreMass]
    ring

theorem decoder_optimal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (T : Tree) :
    (∀ decoder : (o : Obs T) → Ext T, success p T decoder ≤ bayesValue p T) ∧
    ∃ decoder : (o : Obs T) → Ext T, success p T decoder = bayesValue p T := by
  classical
  constructor
  · intro decoder
    exact Finset.sum_le_sum fun o _ => (pointwise_map p hp0 hp1 T o).1 (decoder o)
  · let decoder := fun o : Obs T => Classical.choose (pointwise_map p hp0 hp1 T o).2
    refine ⟨decoder, Finset.sum_congr rfl ?_⟩
    intro o _
    exact Classical.choose_spec (pointwise_map p hp0 hp1 T o).2

theorem randomized_optimal_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (weights : (o : Obs T) → Ext T → ℝ)
    (hnonneg : ∀ o h, 0 ≤ weights o h) (hnormal : ∀ o, ∑ h, weights o h = 1) :
    randomizedSuccess p T weights ≤ bayesValue p T := by
  classical
  apply Finset.sum_le_sum
  intro o _
  calc
    (∑ h, weights o h * jointMass p T o h) ≤ ∑ h, weights o h * scoreMass p T o :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
        ((pointwise_map p hp0 hp1 T o).1 h) (hnonneg o h)
    _ = scoreMass p T o := by rw [← Finset.sum_mul, hnormal o, one_mul]

end
end CompleteHistory
