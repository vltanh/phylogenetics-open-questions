module

public import ConfidenceQDS

@[expose] public section

open scoped BigOperators
open ConfidenceQDS
noncomputable section
namespace ConfidenceQDSChallenge

set_option linter.unusedSectionVars false

section

theorem five_leaf_coverage :
    ∀ a b c d : Option (Fin 4), Distinct4 a b c d →
      ∃ (q : Fin 3) (p : Placement), cherryPair q p a b = true ∧ cherryPair q p c d = true := by
  exact ConfidenceQDS.five_leaf_coverage

theorem five_leaf_realization :
    ∀ (q : Fin 3) (p : Placement), ∃ a b c d : Option (Fin 4),
      Distinct4 a b c d ∧ cherryPair q p a b = true ∧ cherryPair q p c d = true := by
  exact ConfidenceQDS.five_leaf_realization

theorem target_after_deletion :
    ∀ (q : Fin 3) (p : Placement) (r : Fin 3), displaysTarget q p r ↔ q = r := by
  exact ConfidenceQDS.target_after_deletion

theorem partner_after_deletion :
    ∀ (q : Fin 3) (p : Placement) (i j : Fin 4),
      displaysPartner q p i j ↔ partner q p i = j := by
  exact ConfidenceQDS.partner_after_deletion

theorem partner_distinct :
    ∀ (q : Fin 3) (p : Placement) (i : Fin 4), partner q p i ≠ i := by
  exact ConfidenceQDS.partner_distinct

theorem neighborhood_from_cherries {E : Type*} (q : Fin 3) (y : Slot E → Fin 4)
    (hd : y none = q.castSucc)
    (hc : ∀ e, ∃ (s : Fin 3) (p : Placement), displaysTarget s p q ∧
      ∀ i, displaysPartner s p i (y (some (e,i)))) :
    ∃ a : E → Placement, y = neighborhood q a := by
  exact ConfidenceQDS.neighborhood_from_cherries q y hd hc

theorem loss_by_slot {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) (a : E → Placement) :
    totalLoss w y q a = ∑ s, mismatch (w s) (y s) (neighborhood q a s) := by
  exact ConfidenceQDS.loss_by_slot w y q a

theorem score_le_loss {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) (a : E → Placement) : localScore w y q ≤ totalLoss w y q a := by
  exact ConfidenceQDS.score_le_loss w y q a

theorem score_attained {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) : ∃ a : E → Placement, totalLoss w y q a = localScore w y q := by
  exact ConfidenceQDS.score_attained w y q

theorem minimum_exists {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4) :
    ∃ q, IsMinimum w y q := by
  exact ConfidenceQDS.minimum_exists w y

theorem placement_difference :
    ∀ (q r : Fin 3) (p t : Placement), q ≠ r →
      ∃ i : Fin 4, partner q p i ≠ partner r t i := by
  exact ConfidenceQDS.placement_difference

theorem single_difference :
    ∀ (q r : Fin 3) (x i : Fin 4), q ≠ r →
      (partner q (some x) i ≠ partner r (some x) i ↔ i = x) := by
  exact ConfidenceQDS.single_difference

theorem floor_attained {E : Type*} (w : Slot E → ℝ) :
    ∃ i : E → Fin 4, ∀ e, w (some (e, i e)) = floorWeight w (some e) := by
  exact ConfidenceQDS.floor_attained w

theorem group_nonneg {E : Type*} (w : Slot E → ℝ) (hw : ∀ j, 0 ≤ w j)
    (y : Slot E → Fin 4) (q : Fin 3) (a : E → Placement) (g : Option E) :
    0 ≤ groupCost w y q a g := by
  exact ConfidenceQDS.group_nonneg w hw y q a g

theorem group_difference {E : Type*} (w : Slot E → ℝ) (hw : ∀ j, 0 ≤ w j)
    (y : Slot E → Fin 4) (q r : Fin 3) (hne : q ≠ r) (a b : E → Placement)
    (g : Option E) :
    floorWeight w g ≤ groupCost w y q a g ∨ floorWeight w g ≤ groupCost w y r b g := by
  exact ConfidenceQDS.group_difference w hw y q r hne a b g

theorem budget_implies_unique {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (hw : ∀ j, 0 ≤ w j) (B : ℝ) (hs : Separable w B) (y : Slot E → Fin 4)
    (q r : Fin 3) (hq : localScore w y q ≤ B) (hr : localScore w y r ≤ B) : q = r := by
  exact ConfidenceQDS.budget_implies_unique w hw B hs y q r hq hr

theorem split_witness {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (q r : Fin 3) (hne : q ≠ r) (s : Option E → Bool) :
    ∃ (a : E → Placement) (y : Slot E → Fin 4),
      totalLoss w y q a = splitMass w s true ∧ totalLoss w y r a = splitMass w s false ∧
      y none < 3 ∧ ∀ e i, y (some (e,i)) ≠ i := by
  exact ConfidenceQDS.split_witness w q r hne s

theorem exact_budget_criterion {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (hw : ∀ j, 0 ≤ w j) (B : ℝ) :
    Separable w B ↔
      ∀ (y : Slot E → Fin 4) (q r : Fin 3),
        localScore w y q ≤ B → localScore w y r ≤ B → q = r := by
  exact ConfidenceQDS.exact_budget_criterion w hw B

theorem half_mass {E : Type*} [Fintype E] (w : Slot E → ℝ) (B : ℝ)
    (h : 2 * B < ∑ g, floorWeight w g) : Separable w B := by
  exact ConfidenceQDS.half_mass w B h

theorem unit_mass {E : Type*} [Fintype E] :
    (∑ g : Option E, floorWeight (fun _ => 1) g) = (Fintype.card E : ℝ) + 1 := by
  exact ConfidenceQDS.unit_mass

theorem decode_budget {E : Type*} [Fintype E] (w : Slot E → ℝ) (hw : ∀ j, 0 ≤ w j)
    (y : Slot E → Fin 4) (q : Fin 3) (a : E → Placement) (B : ℝ)
    (hs : Separable w B) (hb : totalLoss w y q a ≤ B)
    (r : Fin 3) (hr : IsMinimum w y r) : r = q := by
  exact ConfidenceQDS.decode_budget w hw y q a B hs hb r hr

theorem restrict_loss {A E : Type*} [Fintype A] [Fintype E] (w : A → ℝ)
    (hw : ∀ j, 0 ≤ w j) (index : Slot E → A) (hi : Function.Injective index)
    (label : Slot E → Fin 3 → Fin 4) (y z : A → Fin 3) (q : Fin 3) (a : E → Placement)
    (ht : localView index label z = neighborhood q a) :
    totalLoss (w ∘ index) (localView index label y) q a ≤ reportLoss w y z := by
  exact ConfidenceQDS.restrict_loss w hw index hi label y z q a ht

theorem matrix_recovery {A E X : Type*} [Fintype A] [Fintype E] [Fintype X] [DecidableEq X]
    (o : A → Fin 4 → X) (w : A → ℝ) (hw : ∀ j, 0 ≤ w j)
    (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4)
    (y z r : A → Fin 3) (a : A → E → Placement) (B : ℝ)
    (ht : ∀ t, localView (index t) (label t) z = neighborhood (z t) (a t))
    (hs : ∀ t, Separable (w ∘ index t) B) (hb : reportLoss w y z ≤ B)
    (hr : ∀ t, IsMinimum (w ∘ index t) (localView (index t) (label t) y) (r t)) :
    r = z ∧ quartetMatrix o r = quartetMatrix o z := by
  exact ConfidenceQDS.matrix_recovery o w hw index hi label y z r a B ht hs hb hr

theorem unweighted_recovery {A E X : Type*} [Fintype A] [Fintype E] [Fintype X] [DecidableEq X]
    (o : A → Fin 4 → X) (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4)
    (y z r : A → Fin 3) (a : A → E → Placement)
    (ht : ∀ t, localView (index t) (label t) z = neighborhood (z t) (a t))
    (hb : 2 * reportLoss (fun _ => 1) y z < (Fintype.card E : ℝ) + 1)
    (hr : ∀ t, IsMinimum (fun _ => 1) (localView (index t) (label t) y) (r t)) :
    r = z ∧ quartetMatrix o r = quartetMatrix o z := by
  exact ConfidenceQDS.unweighted_recovery o index hi label y z r a ht hb hr

theorem tree_recovery {A E X : Type*} [Fintype A] [Fintype E] [Fintype X] [DecidableEq X]
    (o : A → Fin 4 → X) (w : A → ℝ) (hw : ∀ j, 0 ≤ w j)
    (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4) (y z r : A → Fin 3) (B : ℝ)
    (hd : ∀ t, localView (index t) (label t) z none = (z t).castSucc)
    (hc : ∀ t e, ∃ (s : Fin 3) (p : Placement), displaysTarget s p (z t) ∧
      ∀ i, displaysPartner s p i (localView (index t) (label t) z (some (e,i))))
    (hs : ∀ t, 2 * B < ∑ g, floorWeight (w ∘ index t) g)
    (hb : reportLoss w y z ≤ B)
    (hr : ∀ t, IsMinimum (w ∘ index t) (localView (index t) (label t) y) (r t)) :
    r = z ∧ quartetMatrix o r = quartetMatrix o z := by
  exact ConfidenceQDS.tree_recovery o w hw index hi label y z r B hd hc hs hb hr

theorem certificate {A E : Type*} [Fintype A] [Fintype E] (w : A → ℝ)
    (hw : ∀ j, 0 ≤ w j) (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4)
    (y z r : A → Fin 3) (a : A → E → Placement)
    (ht : ∀ t, localView (index t) (label t) z = neighborhood (z t) (a t))
    (hc : ∀ t q, q ≠ r t → reportLoss w y r <
      localScore (w ∘ index t) (localView (index t) (label t) y) q)
    (hne : z ≠ r) : reportLoss w y r < reportLoss w y z := by
  exact ConfidenceQDS.certificate w hw index hi label y z r a ht hc hne

theorem strict_certificate {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (hw : ∀ j, 0 ≤ w j) (B : ℝ) (hs : Separable w B)
    (y : Slot E → Fin 4) (q : Fin 3) (a : E → Placement)
    (hb : totalLoss w y q a ≤ B) (r : Fin 3) (hne : r ≠ q) :
    B < localScore w y r := by
  exact ConfidenceQDS.strict_certificate w hw B hs y q a hb r hne

theorem reversed_injective (k : ℕ) : Function.Injective (reversedEnd k) := by
  exact ConfidenceQDS.reversed_injective k

theorem ordered_pairings {k : ℕ} (p : OrderedQuad k) :
    rankQuartet Fin.val p = 0 ∧
    rankQuartet (reversedEnd k) p = if p.val.2.1.val < k then 0 else 2 := by
  exact ConfidenceQDS.ordered_pairings p

theorem reversed_difference {k : ℕ} (p : OrderedQuad k) :
    rankQuartet Fin.val p ≠ rankQuartet (reversedEnd k) p ↔
      p ∈ Finset.univ.image (endQuad (k := k)) := by
  exact ConfidenceQDS.reversed_difference p

theorem end_count (k : ℕ) :
    (Finset.univ.image (endQuad (k := k))).card = k := by
  exact ConfidenceQDS.end_count k

theorem midpoint_table (k : ℕ) (hk : 0 < k) :
    (rankQuartet Fin.val : OrderedQuad k → Fin 3) ≠ rankQuartet (reversedEnd k) ∧
    ∃ y : OrderedQuad k → Fin 3,
      reportLoss (fun _ => 1) y (rankQuartet Fin.val) = (↑(k/2 : ℕ) : ℝ) ∧
      reportLoss (fun _ => 1) y (rankQuartet (reversedEnd k)) = (↑(k - k/2 : ℕ) : ℝ) := by
  exact ConfidenceQDS.midpoint_table k hk

end

section

variable {n : ℕ}

theorem rankOne_injective (F : Five n) : Function.Injective (rankOne F) := by
  exact ConfidenceQDS.rankOne_injective F

theorem rankTwo_injective (F : Five n) : Function.Injective (rankTwo F) := by
  exact ConfidenceQDS.rankTwo_injective F

theorem rankOne_first (F : Five n) : IsFirstCherry (rankOne F) F.a F.b := by
  exact ConfidenceQDS.rankOne_first F

theorem rankTwo_first (F : Five n) : IsFirstCherry (rankTwo F) F.a F.b := by
  exact ConfidenceQDS.rankTwo_first F

theorem local_defect_identity (W : Finset (Fin n) → ℝ) (F : Five n) :
    cherryDefect W (rankTwo F) F - cherryDefect W (rankOne F) F =
      2 * (W {F.a, F.r, F.s, F.t} - W {F.b, F.r, F.s, F.t}) := by
  exact ConfidenceQDS.local_defect_identity W F

theorem local_exchange (W : Finset (Fin n) → ℝ)
    (h : UniversalCherryAdditivity W) (F : Five n) :
    W {F.a, F.r, F.s, F.t} = W {F.b, F.r, F.s, F.t} := by
  exact ConfidenceQDS.local_exchange W h F

theorem local_witness (W : Finset (Fin n) → ℝ) (F : Five n)
    (hne : W {F.a, F.r, F.s, F.t} ≠ W {F.b, F.r, F.s, F.t}) :
    cherryDefect W (rankOne F) F ≠ 0 ∨ cherryDefect W (rankTwo F) F ≠ 0 := by
  exact ConfidenceQDS.local_witness W F hne

theorem exchange_connects (W : Finset (Fin n) → ℝ)
    (hex : ∀ R : Finset (Fin n), R.card = 3 →
      ∀ a b : Fin n, a ∉ R → b ∉ R → W (insert a R) = W (insert b R)) :
    UniformOnQuartets W := by
  exact ConfidenceQDS.exchange_connects W hex

theorem exchange_from_five (W : Finset (Fin n) → ℝ)
    (hex : ∀ F : Five n, W {F.a,F.r,F.s,F.t} = W {F.b,F.r,F.s,F.t}) :
    UniformOnQuartets W := by
  exact ConfidenceQDS.exchange_from_five W hex

theorem universal_rigidity (W : Finset (Fin n) → ℝ)
    (h : UniversalCherryAdditivity W) : UniformOnQuartets W := by
  exact ConfidenceQDS.universal_rigidity W h

theorem uniform_iff_switches (W : Finset (Fin n) → ℝ) :
    UniformOnQuartets W ↔ ∀ F : Five n,
      cherryDefect W (rankTwo F) F - cherryDefect W (rankOne F) F = 0 := by
  exact ConfidenceQDS.uniform_iff_switches W

theorem nonuniform_has_caterpillar_witness (W : Finset (Fin n) → ℝ)
    (h : ¬ UniformOnQuartets W) :
    ∃ F : Five n,
      cherryDefect W (rankOne F) F ≠ 0 ∨ cherryDefect W (rankTwo F) F ≠ 0 := by
  exact ConfidenceQDS.nonuniform_has_caterpillar_witness W h

theorem pendant_corrections_cancel {α : Type*} (d : α → α → ℝ) (h : α → ℝ)
    (a b r s : α) :
    ((d a r + h a + h r) + (d b s + h b + h s) -
      (d a s + h a + h s) - (d b r + h b + h r)) =
      d a r + d b s - d a s - d b r := by
  exact ConfidenceQDS.pendant_corrections_cancel d h a b r s

end

section

theorem nj_table (t : ℝ) (k : Fin 15) : njCriterion t k = criterionTable t k := by
  exact ConfidenceQDS.nj_table t k

theorem nj_minimum_below (t : ℝ) (ht : 0 < t) (h7 : t < 7) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 0 ∨ k = 14 := by
  exact ConfidenceQDS.nj_minimum_below t ht h7 k

theorem nj_minimum_tie (k : Fin 15) :
    IsNJMinimum 7 k ↔ k = 0 ∨ k = 5 ∨ k = 13 ∨ k = 14 := by
  exact ConfidenceQDS.nj_minimum_tie k

theorem nj_minimum_above (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 5 ∨ k = 13 := by
  exact ConfidenceQDS.nj_minimum_above t ht k

theorem wrong_pairs_are_noncherries (k : Fin 15) (h : k = 5 ∨ k = 13) :
    pairAt k ≠ (0,1) ∧ pairAt k ≠ (4,5) := by
  exact ConfidenceQDS.wrong_pairs_are_noncherries k h

theorem example_weights_positive (t : ℝ) (ht : 0 < t) (Q : Finset (Fin 6)) :
    0 < exampleWeight t Q := by
  exact ConfidenceQDS.example_weights_positive t ht Q

theorem normalized_weights_valid (t : ℝ) (ht : 7 < t) (Q : Finset (Fin 6)) :
    0 < exampleWeight t Q / t ∧ exampleWeight t Q / t ≤ 1 := by
  exact ConfidenceQDS.normalized_weights_valid t ht Q

theorem normalized_criterion_formula (t : ℝ) (ht : t ≠ 0) (k : Fin 15) :
    normalizedCriterion t k = (njCriterion t k + 48) / t - 48 := by
  exact ConfidenceQDS.normalized_criterion_formula t ht k

theorem normalized_minimum_iff (t : ℝ) (ht : 0 < t) (k : Fin 15) :
    IsNormalizedMinimum t k ↔ IsNJMinimum t k := by
  exact ConfidenceQDS.normalized_minimum_iff t ht k

theorem normalized_wrong_first_merge (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNormalizedMinimum t k ↔ k = 5 ∨ k = 13 := by
  exact ConfidenceQDS.normalized_wrong_first_merge t ht k

end

end ConfidenceQDSChallenge
