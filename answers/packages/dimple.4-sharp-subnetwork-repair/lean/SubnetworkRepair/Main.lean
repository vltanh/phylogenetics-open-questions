module

public import SubnetworkRepair.Model

set_option autoImplicit false

@[expose] public section

namespace SubnetworkRepairProof

open SubnetworkRepairDraft

open Finset

lemma weights_mono {I : Type*} {w : I → ℝ} (nonnegative : ∀ i, 0 ≤ w i)
    {s t : Finset I} (sub : s ⊆ t) : weightOn w s ≤ weightOn w t :=
  sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nonnegative i)

lemma split_of_conflict {I A : Type*} [DecidableEq I] [DecidableEq A]
    {active covered : Finset I} {left right observed : I → A} {w : I → ℝ}
    {B : ℝ} (nonnegative : ∀ i, 0 ≤ w i)
    (sep : covered ⊆ differing active left right)
    (ha : errorCost active w left observed ≤ B)
    (hb : errorCost active w right observed ≤ B) :
    ∃ side ⊆ covered, weightOn w side ≤ B ∧ weightOn w (covered \ side) ≤ B := by
  refine ⟨covered ∩ differing active left observed, inter_subset_left,
    (weights_mono nonnegative inter_subset_right).trans ha, ?_⟩
  refine le_trans (weights_mono nonnegative ?_) hb
  intro i hi
  obtain ⟨hic, hn⟩ := mem_sdiff.mp hi
  obtain ⟨hia, hd⟩ := mem_filter.mp (sep hic)
  refine mem_filter.mpr ⟨hia, fun he => ?_⟩
  exact hn (mem_inter.mpr ⟨hic, mem_filter.mpr ⟨hia, he ▸ hd⟩⟩)

lemma mixed_cost {I A : Type*} [DecidableEq I] [DecidableEq A]
    {active side : Finset I} {left right : I → A} {w : I → ℝ}
    {B : ℝ} (nonnegative : ∀ i, 0 ≤ w i) (ha : weightOn w side ≤ B)
    (hb : weightOn w (differing active left right \ side) ≤ B) :
    errorCost active w left (fun i => if i ∈ side then right i else left i) ≤ B ∧
    errorCost active w right (fun i => if i ∈ side then right i else left i) ≤ B := by
  constructor
  · refine le_trans (weights_mono nonnegative ?_) ha
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (ite_eq_right hn).symm
  · refine le_trans (weights_mono nonnegative ?_) hb
    intro i hi
    obtain ⟨hia, hd⟩ := mem_filter.mp hi
    have hn : i ∉ side := fun h => hd (ite_eq_left h).symm
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hia, fun h => hd ((ite_eq_right hn).trans h).symm⟩, hn⟩

lemma subset_at_most {I : Type*} [DecidableEq I] (s : Finset I) (k : ℕ) :
    ∃ t ⊆ s, t.card ≤ k ∧ (s \ t).card = s.card - k := by
  obtain ⟨t, ht⟩ := powersetCard_nonempty.mpr (min_le_left s.card k)
  obtain ⟨sub, h⟩ := mem_powersetCard.mp ht
  refine ⟨t, sub, by omega, ?_⟩
  rw [card_sdiff_of_subset sub, h]
  omega

theorem trinet_disagreement_propagates
    {I T A B N : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (coverage : T → Finset I)
    (record : N → I → A) (trinet : N → T → B) (project : I → A → T → B)
    (compatible : ∀ n i t, i ∈ coverage t → project i (record n i) t = trinet n t)
    (left right : N) (t : T) (different : trinet left t ≠ trinet right t) :
    coverage t ∩ active ⊆ differing active (record left) (record right) := by
  intro i hi
  obtain ⟨hit, hia⟩ := mem_inter.mp hi
  refine mem_filter.mpr ⟨hia, fun h => different ?_⟩
  rw [← compatible left i t hit, ← compatible right i t hit, h]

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
  constructor
  · intro a b hab hg
    obtain ⟨t, ht⟩ := separation a b hab hg
    exact (lower t).trans (card_le_card ht)
  · obtain ⟨t, ht⟩ := attains
    obtain ⟨a,b,hab,hg,h⟩ := witness t
    exact ⟨a,b,hab,hg,by rw [h, ht]⟩

theorem unit_budget_partition_criterion {I : Type*} [DecidableEq I]
    (covered : Finset I) (t : ℕ) :
    (∃ left ⊆ covered, left.card ≤ t ∧ (covered \ left).card ≤ t) ↔ covered.card ≤ 2*t := by
  constructor
  · rintro ⟨s,hs,hk,hr⟩
    have := card_le_card_sdiff_add_card (s := covered) (t := s)
    omega
  · intro h
    obtain ⟨s,hs,hk,hr⟩ := subset_at_most covered t
    exact ⟨s,hs,hk,by omega⟩

theorem unit_majority_after_erasures {I A : Type*} [DecidableEq I] [DecidableEq A]
    (covered erased : Finset I) (received : I → A) (correct : A) (d t e : ℕ)
    (enough : d ≤ covered.card) (erasedCount : erased.card ≤ e)
    (errors : ((covered \ erased).filter (fun i => received i ≠ correct)).card ≤ t)
    (gap : 2*t+e < d) :
    (covered \ erased).card < 2 * ((covered \ erased).filter (fun i => received i = correct)).card := by
  have h := card_filter_add_card_filter_not (s := covered \ erased) (fun i => received i = correct)
  have h' := card_le_card_sdiff_add_card (s := covered) (t := erased)
  change ((covered \ erased).filter (fun i => received i = correct)).card +
    ((covered \ erased).filter (fun i => received i ≠ correct)).card =
      (covered \ erased).card at h
  omega

theorem weighted_majority_without_ambiguous_partition
    {I A : Type*} [DecidableEq I] [DecidableEq A]
    (covered : Finset I) (w : I → ℝ) (received : I → A) (correct : A) (B : ℝ)
    (errors : weightOn w (covered.filter (fun i => received i ≠ correct)) ≤ B)
    (noSplit : ¬ ∃ left ⊆ covered, weightOn w left ≤ B ∧ weightOn w (covered \ left) ≤ B) :
    weightOn w (covered.filter (fun i => received i ≠ correct)) <
      weightOn w (covered.filter (fun i => received i = correct)) := by
  refine lt_of_le_of_lt errors (lt_of_not_ge fun h => noSplit ?_)
  refine ⟨_, filter_subset _ _, errors, ?_⟩
  convert h using 2
  ext i
  simp only [mem_sdiff, mem_filter, ne_eq]
  tauto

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
  constructor
  · rintro ⟨a,b,received,hab,hg,ha,hb⟩
    obtain ⟨t,h⟩ := separation a b hab hg
    exact ⟨t, split_of_conflict nonnegative h ha hb⟩
  · rintro ⟨t,side,_,ha,hb⟩
    obtain ⟨a,b,hab,hg,h⟩ := witness t
    rw [← h] at hb
    exact ⟨a,b,_,hab,hg,mixed_cost nonnegative ha hb⟩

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
  intro t
  let votes := fun i => project i (observed i) t
  have h : weightOn w ((coverage t ∩ active).filter (fun i => votes i ≠ trinet truth t)) ≤
      budget := by
    refine le_trans (weights_mono nonnegative ?_) errors
    intro i hi
    obtain ⟨hia,hdis⟩ := mem_filter.mp hi
    obtain ⟨hit,hi'⟩ := mem_inter.mp hia
    refine mem_filter.mpr ⟨hi', fun he => hdis ?_⟩
    exact (congrArg (fun z => project i z t) he.symm).trans (compatible truth i t hit)
  have hv := weighted_majority_without_ambiguous_partition _ _ _ _ _ h (noSplit t)
  have hs := sum_filter_add_sum_filter_not (coverage t ∩ active)
    (fun i => votes i = trinet truth t) w
  change weightOn w ((coverage t ∩ active).filter (fun i => votes i = trinet truth t)) +
    weightOn w ((coverage t ∩ active).filter (fun i => votes i ≠ trinet truth t)) =
      weightOn w (coverage t ∩ active) at hs
  change _ < 2 * weightOn w ((coverage t ∩ active).filter (fun i => votes i = trinet truth t))
  linarith

end SubnetworkRepairProof
