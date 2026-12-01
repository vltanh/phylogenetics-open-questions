import WeightedConversion.Main

namespace WeightedConversionChallenge
open WeightedConversion WeightedConversion.Tree WeightedConversion.History WeightedConversion.Cone
local notation "Tree" => WeightedConversion.Tree
variable {α : Type*} [DecidableEq α]

theorem forced_cherries {S : Tree α} (R : History S) (hS : S.unique) :
    optionCherries R.project ≤ R.D := by
  exact WeightedConversion.forced_cherries R hS

theorem doubled_duplication_bound {S : Tree α} (R : History S) (hS : S.unique)
    (hp : R.project = some S.doubled) : S.size ≤ R.D := by
  exact WeightedConversion.doubled_duplication_bound R hS hp

theorem minimum_duplications_no_losses (S : Tree α) (hS : S.unique)
    (R : History S) (hp : R.project = some S.doubled) (hD : R.D = S.size) :
    R.L = 0 := by
  exact WeightedConversion.minimum_duplications_no_losses S hS R hp hD

theorem copy_conservation {S : Tree α} (R : History S) (hS : S.unique) (a : α) :
    optionCopies a R.project + along a R.losses =
      (if a ∈ S.labels then 1 else 0) + along a R.dups := by
  exact WeightedConversion.copy_conservation R hS a

theorem unpaired_duplication {S : Tree α} (hS : S.unique)
    (R : History S) (hp : R.project = some S.doubled) (P : Pairing R) :
    1 ≤ R.D - P.C := by
  exact WeightedConversion.unpaired_duplication hS R hp P

theorem baseline_cost (S : Tree α) (d l c : ℝ) :
    (Pairing.none (History.baseline S)).cost d l c = S.size * d := by
  exact WeightedConversion.baseline_cost S d l c

theorem optimal_lower_bound (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (R : History S) (hp : R.project = some S.doubled) (P : Pairing R) :
    min (S.size * d) (d + S.size * c) ≤ P.cost d l c := by
  exact WeightedConversion.optimal_lower_bound S hS d l c hd hl hc R hp P

theorem exact_optimum (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    IsLeast (attainable S d l c) (min (S.size * d) (d + S.size * c)) := by
  exact WeightedConversion.exact_optimum S hS d l c hd hl hc

theorem strict_improvement_iff (S : Tree α) (d c : ℝ) :
    min (S.size * d) (d + S.size * c) < S.size * d ↔
      d < S.size * (d - c) := by
  exact WeightedConversion.strict_improvement_iff S d c

theorem every_discount_fails (d l c : ℝ) (hc : 0 ≤ c) (hcd : c < d) (hl : 0 ≤ l) :
    ∃ k : ℕ,
      IsLeast (attainable (comb k) d l c)
        (min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c)) ∧
      min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c) < (k + 1 : ℕ) * d := by
  exact WeightedConversion.every_discount_fails d l c hc hcd hl

theorem positive_unbounded_gap (k : ℕ) :
    let m : ℕ := 2 * k + 3
    let c : ℝ := 1 / m
    0 < c ∧ IsLeast (attainable (comb (2 * k + 2)) 1 1 c) 2 ∧
      (k : ℝ) * 2 < (Pairing.none (History.baseline (comb (2 * k + 2)))).cost 1 1 c := by
  exact WeightedConversion.positive_unbounded_gap k

theorem zero_conversion_optimum (S : Tree ℕ) (hS : S.unique) (l : ℝ) (hl : 0 ≤ l) :
    IsLeast (attainable S 1 l 0) 1 := by
  exact WeightedConversion.zero_conversion_optimum S hS l hl

theorem uniform_lca_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    (∀ S : Tree ℕ, S.unique → IsLeast (attainable S d l c) (S.size * d)) ↔ d ≤ c := by
  exact WeightedConversion.uniform_lca_iff d l c hd hl hc

theorem normalize {S : Tree α} (R : History S) (P : Pairing R) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Normal Q ∧ OptionIso R.project Q.project ∧ Dominates P J := by
  exact WeightedConversion.Cone.normalize R P

theorem weighted_normalization {S : Tree α} (R : History S) (P : Pairing R)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hcd : d ≤ c) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Normal Q ∧ OptionIso R.project Q.project ∧ J.cost d l c ≤ P.cost d l c := by
  exact WeightedConversion.Cone.weighted_normalization R P d l c hd hl hcd

theorem normal_iff_lca_mapped {S : Tree α} (R : History S) (hS : S.unique) :
    Normal R ↔ LcaMapped R := by
  exact WeightedConversion.Cone.normal_iff_lca_mapped R hS

theorem normal_doubled_no_losses (S : Tree α) (hS : S.unique) (R : History S)
    (hn : Normal R) (hp : OptionIso R.project (some S.doubled)) : R.L = 0 := by
  exact WeightedConversion.Cone.normal_doubled_no_losses S hS R hn hp

theorem general_lca_weight_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    UniformLca d l c ↔ d ≤ c := by
  exact WeightedConversion.Cone.general_lca_weight_iff d l c hd hl hc

theorem normal_costs_finite (S G : Tree α) (d l c : ℝ) :
    (NormalCosts S G d l c).Finite := by
  exact WeightedConversion.Cone.normal_costs_finite S G d l c

theorem optimal_lca_exists (S G : Tree α) (hS : S.unique) (hG : G.labels ⊆ S.labels)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hcd : d ≤ c) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Normal Q ∧ LcaMapped Q ∧ OptionIso Q.project (some G) ∧
      IsLeast (GeneralCosts S G d l c) (J.cost d l c) := by
  exact WeightedConversion.Cone.optimal_lca_exists S G hS hG d l c hd hl hcd

theorem general_optimal_lca_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    UniversalLcaOptimum d l c ↔ d ≤ c := by
  exact WeightedConversion.Cone.general_optimal_lca_iff d l c hd hl hc

theorem doubled_duplication_bound_iso {S : Tree α} (R : History S) (hS : S.unique)
    (hp : OptionIso R.project (some S.doubled)) : S.size ≤ R.D := by
  exact WeightedConversion.Cone.doubled_duplication_bound_iso R hS hp

theorem minimum_duplications_no_losses_iso (S : Tree α) (hS : S.unique)
    (R : History S) (hp : OptionIso R.project (some S.doubled)) (hD : R.D = S.size) :
    R.L = 0 := by
  exact WeightedConversion.Cone.minimum_duplications_no_losses_iso S hS R hp hD

theorem unpaired_duplication_iso {S : Tree α} (hS : S.unique)
    (R : History S) (hp : OptionIso R.project (some S.doubled)) (P : Pairing R) :
    1 ≤ R.D - P.C := by
  exact WeightedConversion.Cone.unpaired_duplication_iso hS R hp P

theorem optimal_lower_bound_iso (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (R : History S) (hp : OptionIso R.project (some S.doubled)) (P : Pairing R) :
    min (S.size * d) (d + S.size * c) ≤ P.cost d l c := by
  exact WeightedConversion.Cone.optimal_lower_bound_iso S hS d l c hd hl hc R hp P

theorem exact_optimum_unordered (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    IsLeast (GeneralCosts S S.doubled d l c)
      (min (S.size*d) (d+S.size*c)) := by
  exact WeightedConversion.Cone.exact_optimum_unordered S hS d l c hd hl hc

theorem every_discount_fails_unordered (d l c : ℝ) (hc : 0 ≤ c) (hcd : c < d) (hl : 0 ≤ l) :
    ∃ k : ℕ,
      IsLeast (GeneralCosts (comb k) (comb k).doubled d l c)
        (min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c)) ∧
      min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c) < (k + 1 : ℕ) * d := by
  exact WeightedConversion.Cone.every_discount_fails_unordered d l c hc hcd hl

theorem positive_unbounded_gap_unordered (k : ℕ) :
    let m : ℕ := 2 * k + 3
    let c : ℝ := 1 / m
    0 < c ∧ IsLeast (GeneralCosts (comb (2 * k + 2)) (comb (2 * k + 2)).doubled 1 1 c) 2 ∧
      (k : ℝ) * 2 < (Pairing.none (History.baseline (comb (2 * k + 2)))).cost 1 1 c := by
  exact WeightedConversion.Cone.positive_unbounded_gap_unordered k

theorem zero_conversion_optimum_unordered (S : Tree ℕ) (hS : S.unique) (l : ℝ) (hl : 0 ≤ l) :
    IsLeast (GeneralCosts S S.doubled 1 l 0) 1 := by
  exact WeightedConversion.Cone.zero_conversion_optimum_unordered S hS l hl

theorem uniform_lca_unordered_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    (∀ S : Tree ℕ, S.unique → IsLeast (GeneralCosts S S.doubled d l c) (S.size * d)) ↔ d ≤ c := by
  exact WeightedConversion.Cone.uniform_lca_unordered_iff d l c hd hl hc

open WeightedConversion.General WeightedConversion.General.Marked in
theorem reduced_duplication_bound {S : Tree α} (R : Marked S) (hl : R.Legal)
    (hr : R.Reduced) (hp : R.live = true) :
    R.erase.D ≤ 2 * (Cone.observedSize R.erase.project - 1) := by
  exact WeightedConversion.General.Marked.reduced_duplication_bound R hl hr hp

open WeightedConversion.General in
theorem bounded_capped_history {S : Tree α} (hS : S.unique) (R : History S) (P : Pairing R)
    (hLive : R.project ≠ none) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Q.project = R.project ∧ J.cost d l c ≤ P.cost d l c ∧
      Q.D ≤ 2*(Cone.observedSize R.project-1) ∧
      Capped Q (2*Cone.observedSize R.project-1) ∧
      historyNodes Q ≤ 2*S.size*(2*Cone.observedSize R.project-1)-1 := by
  exact WeightedConversion.General.bounded_capped_history hS R P hLive d l c hd hl hc

open WeightedConversion.General in
theorem bounded_costs_finite (S G : Tree α) (d l c : ℝ) :
    (BoundedCosts S G d l c).Finite := by
  exact WeightedConversion.General.bounded_costs_finite S G d l c

open WeightedConversion.General in
theorem optimal_exists (S G : Tree α) (hS : S.unique) (hG : G.labels ⊆ S.labels)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Cone.OptionIso Q.project (some G) ∧ Q.D ≤ 2*(G.size-1) ∧
      IsLeast (Cone.GeneralCosts S G d l c) (J.cost d l c) := by
  exact WeightedConversion.General.optimal_exists S G hS hG d l c hd hl hc

open WeightedConversion.General in
theorem cellCost_le (d l c : ℝ) (D L C : ℕ) (hD : C ≤ D) (hL : C ≤ L) :
    cellCost d l c D L ≤ d*(D-C : ℕ)+l*(L-C : ℕ)+c*C := by
  exact WeightedConversion.General.cellCost_le d l c D L C hD hL

open WeightedConversion.General in
theorem cellCost_attained (d l c : ℝ) (D L : ℕ) :
    ∃ C : ℕ, C ≤ D ∧ C ≤ L ∧
      d*(D-C : ℕ)+l*(L-C : ℕ)+c*C = cellCost d l c D L := by
  exact WeightedConversion.General.cellCost_attained d l c D L

open WeightedConversion.General in
theorem cellCost_add_both (d l c : ℝ) (D L a : ℕ) :
    cellCost d l c (D+a) (L+a) =
      cellCost d l c D L + (a : ℝ)*min (d+l) c := by
  exact WeightedConversion.General.cellCost_add_both d l c D L a

open WeightedConversion.General in
theorem transitionCost_le (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (q k r h t : ℕ) (hbal : k+h = t+r) :
    transitionCost d l c q k r ≤ cellCost d l c (q+h) t := by
  exact WeightedConversion.General.transitionCost_le d l c hd hl hc q k r h t hbal

open WeightedConversion.General in
theorem transitionCost_formula (d l c : ℝ) (q k r : ℕ) :
    transitionCost d l c q k r =
      d*(q+(r-k) : ℕ)+l*(k-r : ℕ)-max 0 (d+l-c)*(min q (k-r) : ℕ) := by
  exact WeightedConversion.General.transitionCost_formula d l c q k r

open WeightedConversion.Frontier in
theorem price_le_pairing {S : Tree α} (Rs : Forest S) (P : Pairing Rs) (d l c : ℝ) :
    price Rs d l c ≤ P.cost d l c := by
  exact WeightedConversion.Frontier.price_le_pairing Rs P d l c

open WeightedConversion.Frontier in
theorem price_attained {S : Tree α} (Rs : Forest S) (d l c : ℝ) :
    ∃ P : Pairing Rs, P.cost d l c = price Rs d l c := by
  exact WeightedConversion.Frontier.price_attained Rs d l c

open WeightedConversion.Frontier in
theorem terminal_lower_bound {a : α} (Rs : Forest (.leaf a)) (F : List (Tree α)) (k : ℕ)
    (hr : Realizes Rs F k) (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    General.cellCost d l c (leafNative F) k ≤ price Rs d l c := by
  exact WeightedConversion.Frontier.terminal_lower_bound Rs F k hr d l c hd hl hc

open WeightedConversion.Frontier in
theorem terminal_realization (a : α) (F : List (Tree α)) (k : ℕ)
    (hF : ∀ G ∈ F, G.labels ⊆ (Tree.leaf a).labels) (d l c : ℝ) :
    ∃ Rs : Forest (.leaf a), Realizes Rs F k ∧
      price Rs d l c = General.cellCost d l c (leafNative F) k := by
  exact WeightedConversion.Frontier.terminal_realization a F k hF d l c

open WeightedConversion.Frontier in
theorem transition_realization {A B : Tree α} {F J : List (Tree α)} {q : ℕ}
    (hcut : Cuts F J q) (Ps Qs : List (Option (Tree α))) (hroutes : Routes A B J Ps Qs)
    (Ls : Forest A) (Rs : Forest B) (k r : ℕ)
    (hL : Realizes Ls (taskLive Ps) (taskDead Ps+r))
    (hR : Realizes Rs (taskLive Qs) (taskDead Qs+r))
    (hseed : F = [] → k = 0 → r = 0) :
    ∃ Us : Forest (.fork A B), Realizes Us F k ∧
      dups Us = Multiset.replicate (q+(r-k)) (.fork A B)+dups Ls+dups Rs ∧
      losses Us = Multiset.replicate (k-r) (.fork A B)+losses Ls+losses Rs := by
  exact WeightedConversion.Frontier.transition_realization hcut Ps Qs hroutes Ls Rs k r hL hR hseed

open WeightedConversion.Frontier in
theorem transition_decomposition {A B : Tree α} {F : List (Tree α)} {k cap : ℕ}
    (Fs : Forest (.fork A B)) (hF : Realizes Fs F k) (hc : ForestCapped Fs cap) :
    ∃ (J : List (Tree α)) (Ps Qs : List (Option (Tree α)))
      (q h t r : ℕ) (Ls : Forest A) (Rs : Forest B),
      Cuts F J q ∧ Routes A B J Ps Qs ∧
      Realizes Ls (taskLive Ps) (taskDead Ps+r) ∧
      Realizes Rs (taskLive Qs) (taskDead Qs+r) ∧
      k+h = t+r ∧ (F = [] → k = 0 → r = 0) ∧
      dups Fs = Multiset.replicate (q+h) (.fork A B)+dups Ls+dups Rs ∧
      losses Fs = Multiset.replicate t (.fork A B)+losses Ls+losses Rs ∧
      ForestCapped Ls cap ∧ ForestCapped Rs cap := by
  exact WeightedConversion.Frontier.transition_decomposition Fs hF hc

open WeightedConversion.Frontier in
theorem dp_sound {cap : ℕ} {d l c : ℝ} {S : Tree α} {F : List (Tree α)} {k : ℕ} {v : ℝ}
    (hS : S.unique) (h : Schedule cap d l c S F k v) :
    ∃ Rs : Forest S, Realizes Rs F k ∧ price Rs d l c = v := by
  exact WeightedConversion.Frontier.dp_sound hS h

open WeightedConversion.Frontier in
theorem root_sound {S G : Tree α} (hS : S.unique) {d l c v : ℝ}
    (h : v ∈ DPValues S G d l c) : v ∈ Cone.GeneralCosts S G d l c := by
  exact WeightedConversion.Frontier.root_sound hS h

open WeightedConversion.Frontier in
theorem dp_complete {cap : ℕ} (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (S : Tree α) : S.unique → ∀ (Rs : Forest S) (F : List (Tree α)) (k : ℕ),
      Realizes Rs F k → ForestCapped Rs cap →
      ∃ v : ℝ, Schedule cap d l c S F k v ∧ v ≤ price Rs d l c := by
  exact WeightedConversion.Frontier.dp_complete d l c hd hl hc S

open WeightedConversion.Frontier in
theorem root_complete {S G : Tree α} (hS : S.unique) (R : History S)
    (P : WeightedConversion.Pairing R) (hp : Cone.OptionIso R.project (some G))
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ v : ℝ, v ∈ DPValues S G d l c ∧ v ≤ P.cost d l c := by
  exact WeightedConversion.Frontier.root_complete hS R P hp d l c hd hl hc

open WeightedConversion.Frontier in
theorem exact_frontier_optimum (S G : Tree α) (hS : S.unique)
    (hG : G.labels ⊆ S.labels) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ v : ℝ, IsLeast (DPValues S G d l c) v ∧
      IsLeast (Cone.GeneralCosts S G d l c) v ∧
      ∃ R : History S, ∃ P : WeightedConversion.Pairing R,
        Cone.OptionIso R.project (some G) ∧ P.cost d l c = v := by
  exact WeightedConversion.Frontier.exact_frontier_optimum S G hS hG d l c hd hl hc

end WeightedConversionChallenge
