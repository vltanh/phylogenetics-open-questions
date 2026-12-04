import SubnetworkRepair.Model

open scoped BigOperators

namespace SubnetworkRepairDraft

theorem trinet_disagreement_propagates
    {I T A B N : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (coverage : T → Finset I)
    (record : N → I → A) (trinet : N → T → B) (project : I → A → T → B)
    (compatible : ∀ n i t, i ∈ coverage t → project i (record n i) t = trinet n t)
    (left right : N) (t : T) (different : trinet left t ≠ trinet right t) :
    coverage t ∩ active ⊆ differing active (record left) (record right) := by
  sorry

theorem exact_minimum_hamming
    {I T A G N : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (coverage : T → Finset I) (record : N → I → A) (guide : N → G)
    (d : ℕ) (lower : ∀ t, d ≤ (coverage t ∩ active).card)
    (attains : ∃ t, (coverage t ∩ active).card = d)
    (separation : ∀ a b, a ≠ b → guide a = guide b →
      ∃ t, coverage t ∩ active ⊆ differing active (record a) (record b))
    (witness : ∀ t, ∃ a b, a ≠ b ∧ guide a = guide b ∧
      differing active (record a) (record b) = coverage t ∩ active) :
    (∀ a b, a ≠ b → guide a = guide b →
      d ≤ (differing active (record a) (record b)).card) ∧
      ∃ a b, a ≠ b ∧ guide a = guide b ∧
        (differing active (record a) (record b)).card = d := by
  sorry

theorem unit_budget_partition_criterion {I : Type*} [DecidableEq I]
    (covered : Finset I) (t : ℕ) :
    (∃ left ⊆ covered, left.card ≤ t ∧ (covered \ left).card ≤ t) ↔ covered.card ≤ 2*t := by
  sorry

theorem unit_majority_after_erasures {I A : Type*} [DecidableEq I] [DecidableEq A]
    (covered erased : Finset I) (received : I → A) (correct : A) (d t e : ℕ)
    (enough : d ≤ covered.card) (erasedCount : erased.card ≤ e)
    (errors : ((covered \ erased).filter (fun i => received i ≠ correct)).card ≤ t)
    (gap : 2*t+e < d) :
    (covered \ erased).card < 2 * ((covered \ erased).filter (fun i => received i = correct)).card := by
  sorry

theorem weighted_majority_without_ambiguous_partition
    {I A : Type*} [DecidableEq I] [DecidableEq A]
    (covered : Finset I) (w : I → ℝ) (received : I → A) (correct : A) (B : ℝ)
    (errors : weightOn w (covered.filter (fun i => received i ≠ correct)) ≤ B)
    (noSplit : ¬ ∃ left ⊆ covered, weightOn w left ≤ B ∧ weightOn w (covered \ left) ≤ B) :
    weightOn w (covered.filter (fun i => received i ≠ correct)) <
      weightOn w (covered.filter (fun i => received i = correct)) := by
  sorry

theorem weighted_ambiguity_criterion
    {I T A G N : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (coverage : T → Finset I) (record : N → I → A) (guide : N → G)
    (w : I → ℝ) (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (separation : ∀ a b, a ≠ b → guide a = guide b →
      ∃ t, coverage t ∩ active ⊆ differing active (record a) (record b))
    (witness : ∀ t, ∃ a b, a ≠ b ∧ guide a = guide b ∧
      differing active (record a) (record b) = coverage t ∩ active) :
    (∃ a b received, a ≠ b ∧ guide a = guide b ∧
      errorCost active w (record a) received ≤ B ∧ errorCost active w (record b) received ≤ B) ↔
    ∃ t, ∃ side ⊆ coverage t ∩ active,
      weightOn w side ≤ B ∧ weightOn w ((coverage t ∩ active) \ side) ≤ B := by
  sorry

theorem weighted_majority_identifies_each_trinet
    {I T A B N : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (active : Finset I) (coverage : T → Finset I)
    (record : N → I → A) (trinet : N → T → B) (project : I → A → T → B)
    (compatible : ∀ n i t, i ∈ coverage t → project i (record n i) t = trinet n t)
    (truth : N) (observed : I → A) (w : I → ℝ) (budget : ℝ)
    (nonnegative : ∀ i, 0 ≤ w i)
    (errors : errorCost active w (record truth) observed ≤ budget)
    (noSplit : ∀ t, ¬ ∃ left ⊆ coverage t ∩ active,
      weightOn w left ≤ budget ∧ weightOn w ((coverage t ∩ active) \ left) ≤ budget) :
    ∀ t, weightOn w (coverage t ∩ active) <
      2 * voteMass active coverage (fun i t => project i (observed i) t) w t (trinet truth t) := by
  sorry

end SubnetworkRepairDraft
