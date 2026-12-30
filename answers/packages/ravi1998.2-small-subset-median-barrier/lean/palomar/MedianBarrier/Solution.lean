module

public import MedianBarrier.Transfer

@[expose] public section
namespace MedianBarrierChallenge

open Finset MedianBarrier

section

theorem word_attained {α : Type*} (d : Option α → Option α → ℕ)
    (w v : List α) : ∃ r, leftWord r = w ∧ rightWord r = v ∧ wordScore d r = wordMetric d w v := by
  exact MedianBarrier.word_attained d w v

theorem word_lower {α : Type*} (d : Option α → Option α → ℕ) (r : List (Column α)) :
    wordMetric d (leftWord r) (rightWord r) ≤ wordScore d r := by
  exact MedianBarrier.word_lower d r

theorem word_reversal {α : Type*} (d : Option α → Option α → ℕ)
    (hd : IsMetricScoring d) (r : List (Column α)) :
    leftWord (r.map Prod.swap) = rightWord r ∧ rightWord (r.map Prod.swap) = leftWord r ∧
      wordScore d (r.map Prod.swap) = wordScore d r := by
  exact MedianBarrier.word_reversal d hd r

theorem word_zero {α : Type*} (d : Option α → Option α → ℕ) (hd : IsMetricScoring d)
    (r : List (Column α)) (hz : wordScore d r = 0) : leftWord r = rightWord r := by
  exact MedianBarrier.word_zero d hd r hz

theorem word_self {α : Type*} (d : Option α → Option α → ℕ) (hd : IsMetricScoring d)
    (w : List α) : wordMetric d w w = 0 := by
  exact MedianBarrier.word_self d hd w

theorem word_splice {α : Type*} (d : Option α → Option α → ℕ) (hd : IsMetricScoring d)
    (r s : List (Column α)) (h : rightWord r = leftWord s) :
    ∃ t, leftWord t = leftWord r ∧ rightWord t = rightWord s ∧
      wordScore d t ≤ wordScore d r + wordScore d s := by
  exact MedianBarrier.word_splice d hd r s h

theorem words_metric {α : Type*} (d : Option α → Option α → ℕ) (hd : IsMetricScoring d) :
    IsMetricScoring (wordMetric d) := by
  exact MedianBarrier.words_metric d hd

theorem delete_columns_words {α : Type*} (w : List α) :
    leftWord (deleteColumns w) = w ∧ rightWord (deleteColumns w) = [] := by
  exact MedianBarrier.delete_columns_words w

theorem delete_columns_cost {α : Type*} (d : α → α → ℕ) (g : ℕ) (w : List α) :
    alignmentCost d g (deleteColumns w) = g * w.length := by
  exact MedianBarrier.delete_columns_cost d g w

theorem cost_right_empty {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (a : List (Column α)) (h : rightWord a = []) :
    alignmentCost d g a = g * (leftWord a).length := by
  exact MedianBarrier.cost_right_empty d g a h

theorem edit_delete_all {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) : editTo d g w y ≤ g * (w.length + 1) := by
  exact MedianBarrier.edit_delete_all d g w y

theorem edit_le_alignment {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (a : List (Column α)) (y : α) (h : rightWord a = [y]) :
    editTo d g (leftWord a) y ≤ alignmentCost d g a := by
  exact MedianBarrier.edit_le_alignment d g a y h

theorem edit_attained {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) :
    ∃ a : List (Column α), leftWord a = w ∧ rightWord a = [y] ∧
      alignmentCost d g a = editTo d g w y := by
  exact MedianBarrier.edit_attained d g w y

theorem edit_to_is_column_minimum {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) :
    (∀ a : List (Column α), leftWord a = w → rightWord a = [y] →
      editTo d g w y ≤ alignmentCost d g a) ∧
    (∃ a : List (Column α), leftWord a = w ∧ rightWord a = [y] ∧
      alignmentCost d g a = editTo d g w y) := by
  exact MedianBarrier.edit_to_is_column_minimum d g w y

theorem edit_length_bound {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) : g * w.length ≤ editTo d g w y + g := by
  exact MedianBarrier.edit_length_bound d g w y

theorem nonsingleton_edit_lower {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) (h : w.length ≠ 1) : g ≤ editTo d g w y := by
  exact MedianBarrier.nonsingleton_edit_lower d g w y h

theorem edit_singleton {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (x y : α) (h : d x y ≤ 2 * g) : editTo d g [x] y = d x y := by
  exact MedianBarrier.edit_singleton d g x y h

theorem distance_self {n p : ℕ} (M : ℕ) (x : Letter n p) :
    distance M x x = 0 := by
  exact MedianBarrier.distance_self M x

theorem distance_symmetric {n p : ℕ} (M : ℕ) (x y : Letter n p) :
    distance M x y = distance M y x := by
  exact MedianBarrier.distance_symmetric M x y

theorem distance_upper {n p : ℕ} (M : ℕ) (x y : Letter n p) :
    distance M x y ≤ 2 * M := by
  exact MedianBarrier.distance_upper M x y

theorem distance_positive {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (x y : Letter n p) (h : x ≠ y) : 0 < distance M x y := by
  exact MedianBarrier.distance_positive M hM x y h

theorem distance_triangle {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (x y z : Letter n p) : distance M x z ≤ distance M x y + distance M y z := by
  exact MedianBarrier.distance_triangle M hM x y z

theorem scoring_is_metric {n p : ℕ} (M : ℕ) (hM : 3 ≤ M) :
    IsMetricScoring (@symbolDistance n p M) := by
  exact MedianBarrier.scoring_is_metric M hM

theorem scoring_range {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (x y : Option (Letter n p)) (hxy : x ≠ y) :
    M - 1 ≤ symbolDistance M x y ∧ symbolDistance M x y ≤ 3 * M := by
  exact MedianBarrier.scoring_range M hM x y hxy

theorem distance_to_leaf_hub {n p : ℕ} (M : ℕ) (i : Fin n) :
    distance M (.hub : Letter n p) (.leaf i) = M := by
  exact MedianBarrier.distance_to_leaf_hub M i

theorem distance_to_leaf_leaf {n p : ℕ} (M : ℕ) (i j : Fin n) :
    distance M (.leaf i : Letter n p) (.leaf j) =
      if i = j then 0 else 2 * (M - 1) := by
  exact MedianBarrier.distance_to_leaf_leaf M i j

theorem distance_to_leaf_decoy {n p : ℕ} (M : ℕ) (S : Block n p) (i : Fin n) :
    distance M (.decoy S) (.leaf i) = if i ∈ S.val then M - 1 else 2 * M := by
  exact MedianBarrier.distance_to_leaf_decoy M S i

theorem decoy_leaf_lower {n p : ℕ} (M : ℕ) (S : Block n p) (i : Fin n) :
    M - 1 ≤ distance M (.decoy S) (.leaf i) := by
  exact MedianBarrier.decoy_leaf_lower M S i

theorem word_singleton {n p : ℕ} (M : ℕ) (x : Letter n p) (i : Fin n) :
    wordDistance M [x] i = distance M x (.leaf i) := by
  exact MedianBarrier.word_singleton M x i

theorem subset_hub_cost {n p : ℕ} (M : ℕ) (A : Finset (Fin n)) :
    subsetCost M A ([.hub] : List (Letter n p)) = A.card * M := by
  exact MedianBarrier.subset_hub_cost M A

theorem subset_decoy_supported {n p : ℕ} (M : ℕ) (A : Finset (Fin n))
    (S : Block n p) (hAS : A ⊆ S.val) :
    subsetCost M A [.decoy S] = A.card * (M - 1) := by
  exact MedianBarrier.subset_decoy_supported M A S hAS

theorem sum_zero_at {n : ℕ} (A : Finset (Fin n)) (j : Fin n) (c : ℕ) :
    (∑ i ∈ A, if j = i then 0 else c) = c * (A.erase j).card := by
  exact MedianBarrier.sum_zero_at A j c

theorem subset_leaf_cost {n p : ℕ} (M : ℕ) (A : Finset (Fin n)) (j : Fin n) :
    subsetCost M A ([.leaf j] : List (Letter n p)) = 2 * (M - 1) * (A.erase j).card := by
  exact MedianBarrier.subset_leaf_cost M A j

theorem subset_nonsingleton_lower {n p : ℕ} (M : ℕ) (A : Finset (Fin n))
    (w : List (Letter n p)) (hw : w.length ≠ 1) :
    A.card * gap M ≤ subsetCost M A w := by
  exact MedianBarrier.subset_nonsingleton_lower M A w hw

theorem every_subset_median_is_singleton {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (A : Finset (Fin n)) (hA : A.Nonempty) (w : List (Letter n p))
    (hw : IsMedian M A w) : w.length = 1 := by
  exact MedianBarrier.every_subset_median_is_singleton M hM A hA w hw

theorem extend_to_block {n p : ℕ} (A : Finset (Fin n)) (hA : A.card ≤ p)
    (hn : p ≤ n) : ∃ S : Block n p, A ⊆ S.val := by
  exact MedianBarrier.extend_to_block A hA hn

theorem hub_is_no_small_subset_median {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hn : p ≤ n) (A : Finset (Fin n)) (hA : A.Nonempty) (hp : A.card ≤ p) :
    ¬ IsMedian M A ([.hub] : List (Letter n p)) := by
  exact MedianBarrier.hub_is_no_small_subset_median M hM hn A hA hp

theorem leaf_is_candidate {n p : ℕ} (M : ℕ) (hp : 1 ≤ p) (j : Fin n) :
    IsCandidate M ([.leaf j] : List (Letter n p)) := by
  exact MedianBarrier.leaf_is_candidate M hp j

theorem decoy_is_median {n p : ℕ} (M : ℕ) (hp : 2 ≤ p)
    (S : Block n p) : IsMedian M S.val [.decoy S] := by
  exact MedianBarrier.decoy_is_median M hp S

theorem decoy_is_candidate {n p : ℕ} (M : ℕ) (hp : 2 ≤ p) (S : Block n p) :
    IsCandidate M [.decoy S] := by
  exact MedianBarrier.decoy_is_candidate M hp S

theorem candidate_characterization {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : p ≤ n) (w : List (Letter n p)) :
    IsCandidate M w ↔ ∃ x : Letter n p, x ≠ .hub ∧ w = [x] := by
  exact MedianBarrier.candidate_characterization M hM hp hn w

theorem sum_membership {n : ℕ} (S : Finset (Fin n)) (a b : ℕ) :
    (∑ i : Fin n, if i ∈ S then a else b) = a * S.card + b * (n - S.card) := by
  exact MedianBarrier.sum_membership S a b

theorem star_hub_cost {n p : ℕ} (M : ℕ) :
    starCost M ([.hub] : List (Letter n p)) = n * M := by
  exact MedianBarrier.star_hub_cost M

theorem star_leaf_cost {n p : ℕ} (M : ℕ) (j : Fin n) :
    starCost M ([.leaf j] : List (Letter n p)) = leafCost n M := by
  exact MedianBarrier.star_leaf_cost M j

theorem star_decoy_cost {n p : ℕ} (M : ℕ) (S : Block n p) :
    starCost M [.decoy S] = decoyCost n p M := by
  exact MedianBarrier.star_decoy_cost M S

theorem leaf_cost_int (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M) :
    (leafCost n M : ℤ) = 2 * ((M : ℤ) - 1) * ((n : ℤ) - 1) := by
  exact MedianBarrier.leaf_cost_int n M hn hM

theorem decoy_cost_int (n p M : ℕ) (hn : p ≤ n) (hM : 1 ≤ M) :
    (decoyCost n p M : ℤ) = 2 * (M : ℤ) * n - ((M : ℤ) + 1) * p := by
  exact MedianBarrier.decoy_cost_int n p M hn hM

theorem strict_point_gaps {n p M : ℕ} (hp : 2 ≤ p) (hM : 3 ≤ M)
    (hn : 2 * p + 2 ≤ n) : n * M < leafCost n M ∧ n * M < decoyCost n p M := by
  exact MedianBarrier.strict_point_gaps hp hM hn

theorem hub_is_unique_global_optimum {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : 2 * p + 2 ≤ n) (w : List (Letter n p)) :
    n * M ≤ starCost M w ∧ (starCost M w = n * M ↔ w = [.hub]) := by
  exact MedianBarrier.hub_is_unique_global_optimum M hM hp hn w

theorem candidate_cost_lower {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : p ≤ n) (w : List (Letter n p)) (hw : IsCandidate M w) :
    poolCost n p M ≤ starCost M w := by
  exact MedianBarrier.candidate_cost_lower M hM hp hn w hw

theorem candidate_cost_attained {n p : ℕ} (M : ℕ) (hp : 2 ≤ p) (hn : p ≤ n) :
    ∃ w : List (Letter n p), IsCandidate M w ∧ starCost M w = poolCost n p M := by
  exact MedianBarrier.candidate_cost_attained M hp hn

theorem exact_pool_optimum {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : p ≤ n) :
    (∀ w : List (Letter n p), IsCandidate M w → poolCost n p M ≤ starCost M w) ∧
    (∃ w : List (Letter n p), IsCandidate M w ∧ starCost M w = poolCost n p M) := by
  exact MedianBarrier.exact_pool_optimum M hM hp hn

theorem triple_pool_value (n : ℕ) (hn : 8 ≤ n) :
    poolCost n 3 n = 2 * (n - 1) ^ 2 := by
  exact MedianBarrier.triple_pool_value n hn

theorem witness_parameters {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) :
    2 * p + 2 ≤ witnessSize p q ∧ 3 ≤ witnessSize p q ∧
    (q : ℤ) * ((p : ℤ) + 4) < (witnessSize p q : ℤ) := by
  exact MedianBarrier.witness_parameters hp hq

theorem witness_cost_gap {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) :
    let n := witnessSize p q
    (2 * (q : ℤ) - 1) * (n : ℤ) ^ 2 < (q : ℤ) * (leafCost n n : ℤ) ∧
    (2 * (q : ℤ) - 1) * (n : ℤ) ^ 2 < (q : ℤ) * (decoyCost n p n : ℤ) := by
  exact MedianBarrier.witness_cost_gap hp hq

theorem no_factor_below_two (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (w : List (Letter (witnessSize p q) p))
    (hw : IsCandidate (witnessSize p q) w) :
    (2 * (q : ℤ) - 1) * (witnessSize p q : ℤ) ^ 2 <
      (q : ℤ) * (starCost (witnessSize p q) w : ℤ) := by
  exact MedianBarrier.no_factor_below_two p q hp hq w hw

theorem triple_star_obstruction (n : ℕ) (hn : 8 ≤ n) :
    starCost n ([.hub] : List (Letter n 3)) = n ^ 2 ∧
    (∀ w : List (Letter n 3), n ^ 2 ≤ starCost n w ∧
      (starCost n w = n ^ 2 ↔ w = [.hub])) ∧
    (∀ w : List (Letter n 3), IsCandidate n w →
      2 * (n - 1) ^ 2 ≤ starCost n w) ∧
    (∃ w : List (Letter n 3), IsCandidate n w ∧ starCost n w = 2 * (n - 1) ^ 2) := by
  exact MedianBarrier.triple_star_obstruction n hn

theorem double_incidence {n : ℕ} (v : Fin n → ℕ) :
    (∑ j, ∑ i, if j = i then 0 else v j + v i) = 2 * (n - 1) * ∑ i, v i := by
  exact MedianBarrier.double_incidence v

theorem star_medoid_upper {α : Type*} {n : ℕ} (d : α → α → ℕ)
    (hd : IsMetricScoring d) (leaves : Fin n → α) (center : α) (hn : 0 < n) :
    ∃ j : Fin n, n * metricStarCost d leaves (leaves j) ≤
      2 * (n - 1) * metricStarCost d leaves center := by
  exact MedianBarrier.star_medoid_upper d hd leaves center hn

theorem light_subset {n p : ℕ} (h : p ≤ n) (f : Fin n → ℕ) :
    ∃ S : Finset (Fin n), S.card = p ∧ n * (∑ i ∈ S, f i) ≤ p * ∑ i, f i := by
  exact MedianBarrier.light_subset h f

theorem subset_triangle {α : Type*} {n p : ℕ} (d : α → α → ℕ) (hd : IsMetricScoring d)
    (l : Fin n → α) (x z : α) (S : Finset (Fin n)) (hc : S.card = p)
    (h : MetricMedian d l S z) :
    p*d z x ≤ 2 * ∑ i ∈ S, d x (l i) ∧
      metricStarCost d l z + (∑ i ∈ S, d x (l i)) ≤
        metricStarCost d l x + (n-p)*d z x + ∑ i ∈ S, d z (l i) := by
  exact MedianBarrier.subset_triangle d hd l x z S hc h

theorem subset_bound {α : Type*} {n p : ℕ} (d : α → α → ℕ) (hd : IsMetricScoring d)
    (l : Fin n → α) (x z : α) (S : Finset (Fin n)) (hc : S.card = p) (hp : 0 < p)
    (h : MetricMedian d l S z)
    (hl : n * (∑ i ∈ S, d x (l i)) ≤ p * metricStarCost d l x) :
    n * metricStarCost d l z ≤ (n+2*(n-p))*metricStarCost d l x ∧
      (n * metricStarCost d l z = (n+2*(n-p))*metricStarCost d l x →
        MetricMedian d l S x) := by
  exact MedianBarrier.subset_bound d hd l x z S hc hp h hl

theorem representative_bound {α : Type*} {n p : ℕ} (d : α → α → ℕ)
    (hd : IsMetricScoring d) (l : Fin n → α) (x : α) (hp : 0 < p) (hn : p ≤ n)
    (allowed : α → Prop) (h : RepresentativePool d l p allowed) :
    ∃ z, allowed z ∧ n * metricStarCost d l z ≤ finiteBound n p * metricStarCost d l x := by
  exact MedianBarrier.representative_bound d hd l x hp hn allowed h

theorem pair_at_equality {α : Type*} {n p : ℕ} (d : α → α → ℕ)
    (hd : IsMetricScoring d) (l : Fin n → α) (x : α) (hp : 2 ≤ p) (hn : p ≤ n)
    (h : ∀ i, 2*(n-1) * metricStarCost d l x ≤ n * metricStarCost d l (l i)) :
    AllMedians d l p x := by
  exact MedianBarrier.pair_at_equality d hd l x hp hn h

theorem all_ties_strict {α : Type*} {n p : ℕ} (d : α → α → ℕ)
    (hd : IsMetricScoring d) (l : Fin n → α) (x : α)
    (hp : 2 ≤ p) (hn : p < n) (hx : 0 < metricStarCost d l x)
    (hex : ∀ S : Finset (Fin n), S.card = p → ∃ z, MetricMedian d l S z) :
    ∃ z, AllMedians d l p z ∧ n*metricStarCost d l z < finiteBound n p*metricStarCost d l x := by
  exact MedianBarrier.all_ties_strict d hd l x hp hn hx hex

theorem sharp_self {n p : ℕ} (a : ℕ) (x : Letter n p) :
    sharp a x x = 0 := by
  exact MedianBarrier.sharp_self a x

theorem sharp_symmetric {n p : ℕ} (a : ℕ) (x y : Letter n p) :
    sharp a x y = sharp a y x := by
  exact MedianBarrier.sharp_symmetric a x y

theorem sharp_upper {n p : ℕ} (a : ℕ) (ha : 1 ≤ a) (x y : Letter n p) :
    sharp a x y ≤ 3 * a := by
  exact MedianBarrier.sharp_upper a ha x y

theorem sharp_positive {n p : ℕ} (a : ℕ) (ha : 1 ≤ a)
    (x y : Letter n p) (h : x ≠ y) : 0 < sharp a x y := by
  exact MedianBarrier.sharp_positive a ha x y h

theorem sharp_triangle {n p : ℕ} (a : ℕ) (ha : 1 ≤ a)
    (x y z : Letter n p) : sharp a x z ≤ sharp a x y + sharp a y z := by
  exact MedianBarrier.sharp_triangle a ha x y z

theorem sharp_is_metric {n p : ℕ} (a : ℕ) (ha : 1 ≤ a) :
    IsMetricScoring (@sharpSymbol n p a) := by
  exact MedianBarrier.sharp_is_metric a ha

theorem sharp_range {n p : ℕ} (a : ℕ) (ha : 1 ≤ a)
    (x y : Option (Letter n p)) (hxy : x ≠ y) :
    a ≤ sharpSymbol a x y ∧ sharpSymbol a x y ≤ 3 * a := by
  exact MedianBarrier.sharp_range a ha x y hxy

theorem sharp_singleton {n p a : ℕ} (ha : 1 ≤ a) (x y : Letter n p) :
    editTo (sharp a) (3*a) [x] y = sharp a x y := by
  exact MedianBarrier.sharp_singleton ha x y

theorem support_dominates {n p a : ℕ} (ha : 1 ≤ a) (S : Block n p)
    (x : Letter n p) (hx : x ≠ .hub) (hm : ∀ i, x = .leaf i → i ∈ S.val) :
    sharp a (.decoy S) x ≤ sharp a .hub x ∧ sharp a .hub x < 3*a ∧
      ((∃ i, x = .leaf i) ∨ x = .decoy S → sharp a (.decoy S) x < sharp a .hub x) := by
  exact MedianBarrier.support_dominates ha S x hx hm

theorem sharp_pool_forward {n p a : ℕ} (ha : 1 ≤ a) (hn : p ≤ n)
    (w : List (Letter n p)) (hw : SharpPool a w) : Nonhub w := by
  exact MedianBarrier.sharp_pool_forward ha hn w hw

theorem sharp_pair_lower {n p a : ℕ} (ha : 1 ≤ a) (w : List (Letter n p))
    {i j : Fin n} (hij : i ≠ j) :
    2*a ≤ editTo (sharp a) (3*a) w (.leaf i) + editTo (sharp a) (3*a) w (.leaf j) := by
  exact MedianBarrier.sharp_pair_lower ha w hij

theorem sharp_pool_exact {n p a : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) (hn : p ≤ n)
    (w : List (Letter n p)) : SharpPool a w ↔ Nonhub w := by
  exact MedianBarrier.sharp_pool_exact ha hp hn w

theorem common_competitor {n p k : ℕ} (hp : k ≤ p) (hn : p ≤ n) (hk : 0 < k)
    (s : Fin k → Letter n p) (hs : ∀ i, s i ≠ .hub) :
    ∃ S : Block n p, (∀ j i, s j = .leaf i → i ∈ S.val) ∧
      ∃ j, (∃ i, s j = .leaf i) ∨ s j = .decoy S := by
  exact MedianBarrier.common_competitor hp hn hk s hs

theorem median_stability {n p a k : ℕ} (ha : 1 ≤ a) (hp : k ≤ p) (hn : p ≤ n)
    (hk : 0 < k) (s : Fin k → Letter n p) (hs : ∀ i, s i ≠ .hub)
    (w : List (Letter n p)) (hw : ∀ z, sampleCost a s w ≤ sampleCost a s z) :
    Nonhub w := by
  exact MedianBarrier.median_stability ha hp hn hk s hs w hw

theorem iterated_pool_exact {n p a : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) (hn : p ≤ n)
    (w : List (Letter n p)) : Generated a w ↔ Nonhub w := by
  exact MedianBarrier.iterated_pool_exact ha hp hn w

theorem sharp_hub {n p a : ℕ} (ha : 1 ≤ a) :
    sharpStar a ([.hub] : List (Letter n p)) = n*(a+1) := by
  exact MedianBarrier.sharp_hub ha

theorem sharp_leaf {n p a : ℕ} (ha : 1 ≤ a) (j : Fin n) :
    sharpStar a ([.leaf j] : List (Letter n p)) = 2*(n-1)*a := by
  exact MedianBarrier.sharp_leaf ha j

theorem sharp_decoy {n p a : ℕ} (ha : 1 ≤ a) (S : Block n p) (hn : p ≤ n) :
    sharpStar a [.decoy S] = (n+2*(n-p))*a := by
  exact MedianBarrier.sharp_decoy ha S hn

theorem sharp_pool_value {n p a : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) (hn : p ≤ n) :
    (∀ w : List (Letter n p), Generated a w → finiteBound n p*a ≤ sharpStar a w) ∧
    (∃ w : List (Letter n p), SharpPool a w ∧ sharpStar a w = finiteBound n p*a) := by
  exact MedianBarrier.sharp_pool_value ha hp hn

theorem sharp_optimum {n p a : ℕ} (hp : 2 ≤ p) (hn : p < n) (ha : n < a)
    (w : List (Letter n p)) :
    n*(a+1) ≤ sharpStar a w ∧ (sharpStar a w = n*(a+1) ↔ w = [.hub]) := by
  exact MedianBarrier.sharp_optimum hp hn ha w

theorem finite_witness (n p q : ℕ) (hp : 2 ≤ p) (hn : p < n) (hq : 1 ≤ q) :
    ∃ a, n < a ∧ IsMetricScoring (@sharpSymbol n p a) ∧
      (∀ w : List (Letter n p),
        sharpStar a ([.hub] : List (Letter n p)) ≤ sharpStar a w ∧
          (sharpStar a w = sharpStar a ([.hub] : List (Letter n p)) ↔ w = [.hub])) ∧
      (∀ w : List (Letter n p), Generated a w →
        (q*finiteBound n p-1) * sharpStar a ([.hub] : List (Letter n p)) < q*n*sharpStar a w) := by
  exact MedianBarrier.finite_witness n p q hp hn hq

theorem word_median_exists {α : Type*} {n : ℕ} (d : Option α → Option α → ℕ)
    (l : Fin n → List α) (S : Finset (Fin n)) :
    ∃ z, MetricMedian (wordMetric d) l S z := by
  exact MedianBarrier.word_median_exists d l S

theorem strict_word_bound {α : Type*} {n p : ℕ} (d : Option α → Option α → ℕ)
    (hd : IsMetricScoring d) (l : Fin n → List α) (x : List α)
    (hp : 2 ≤ p) (hn : p < n) (hx : 0 < metricStarCost (wordMetric d) l x) :
    ∃ z, AllMedians (wordMetric d) l p z ∧
      n*metricStarCost (wordMetric d) l z <
        finiteBound n p * metricStarCost (wordMetric d) l x := by
  exact MedianBarrier.strict_word_bound d hd l x hp hn hx

theorem sharp_score {n p : ℕ} (a : ℕ) (r : List (Column (Letter n p))) :
    wordScore (sharpSymbol a) r = alignmentCost (sharp a) (3*a) r := by
  exact MedianBarrier.sharp_score a r

theorem sharp_word {n p : ℕ} (a : ℕ) (w : List (Letter n p)) (x : Letter n p) :
    wordMetric (sharpSymbol a) w [x] = editTo (sharp a) (3*a) w x := by
  exact MedianBarrier.sharp_word a w x

theorem sharp_objective {n p : ℕ} (a : ℕ) (w : List (Letter n p)) :
    metricStarCost (wordMetric (sharpSymbol a)) (sharpLeaves n p) w = sharpStar a w := by
  exact MedianBarrier.sharp_objective a w

theorem sharp_seed {n p : ℕ} (a : ℕ) (w : List (Letter n p)) :
    AllMedians (wordMetric (sharpSymbol a)) (sharpLeaves n p) p w ↔ SharpPool a w := by
  exact MedianBarrier.sharp_seed a w

theorem hull_exact {n p a : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) (hn : p ≤ n)
    (w : List (Letter n p)) :
    MedianHull (wordMetric (sharpSymbol a)) (sharpLeaves n p) p w ↔ Generated a w := by
  exact MedianBarrier.hull_exact ha hp hn w

theorem sharp_word_witness (n p q : ℕ) (hp : 2 ≤ p) (hn : p < n) (hq : 1 ≤ q) :
    ∃ a, n < a ∧ IsMetricScoring (@sharpSymbol n p a) ∧
      (∀ w, metricStarCost (wordMetric (sharpSymbol a)) (sharpLeaves n p) w ≥ n*(a+1)) ∧
      (∀ w, MedianHull (wordMetric (sharpSymbol a)) (sharpLeaves n p) p w →
        (q*finiteBound n p-1) * (n*(a+1)) <
          q*n*metricStarCost (wordMetric (sharpSymbol a)) (sharpLeaves n p) w) := by
  exact MedianBarrier.sharp_word_witness n p q hp hn hq

end

end MedianBarrierChallenge
