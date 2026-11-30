import SuperquartetCache.Execution

namespace SuperquartetCacheChallenge

open SuperquartetCache
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

theorem incremental_exact (w : Weight α) (S : Finset α) (x : Move α) :
    update w S x (aggregate w S) = aggregate w (after S x) := by
  exact SuperquartetCache.incremental_exact w S x

theorem confidence_exact (w : Weight α) (S : Finset α) (x : Move α) (p : Finset α) :
    confidence (after S x) (update w S x (aggregate w S)) p =
      confidence (after S x) (aggregate w (after S x)) p := by
  exact SuperquartetCache.confidence_exact w S x p

theorem greedy_trace_exact (w : Weight α) (pick : Chooser α) (fuel : ℕ) (S : Finset α) :
    incrementalChoices w pick fuel S (aggregate w S) = fullChoices w pick fuel S := by
  exact SuperquartetCache.greedy_trace_exact w pick fuel S

theorem born_membership (S : Finset α) (x : Move α) (hf : x.fresh ∉ survivors S x)
    (q : Finset α) :
    q ∈ born S x ↔ q ⊆ after S x ∧ q.card = 4 ∧ x.fresh ∈ q := by
  exact SuperquartetCache.born_membership S x hf q

theorem born_card (S : Finset α) (x : Move α) (hf : x.fresh ∉ survivors S x) :
    (born S x).card = (survivors S x).card.choose 3 := by
  exact SuperquartetCache.born_card S x hf

theorem born_not_previously_seen (S U : Finset α) (x : Move α)
    (hf : x.fresh ∉ U) (hSU : S ⊆ U) (q : Finset α) (hq : q ∈ born S x) :
    ¬q ⊆ U := by
  exact SuperquartetCache.born_not_previously_seen S U x hf hSU q hq

theorem actual_full_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualFullCost S xs = fullCalls xs.length := by
  exact SuperquartetCache.actual_full_cost U S xs h hc

theorem actual_cache_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualCacheCost S xs = birthCalls xs.length := by
  exact SuperquartetCache.actual_cache_cost U S xs h hc

theorem actual_death_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualDeathCost S xs = deathCalls xs.length := by
  exact SuperquartetCache.actual_death_cost U S xs h hc

theorem actual_recompute_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualCacheCost S xs + actualDeathCost S xs = 2 * birthCalls xs.length - 1 := by
  exact SuperquartetCache.actual_recompute_cost U S xs h hc

theorem required_keys_card (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    (requiredKeys S xs).card = birthCalls xs.length := by
  exact SuperquartetCache.required_keys_card U S xs h hc

theorem full_calls_closed (t : ℕ) : fullCalls t = (t + 5).choose 5 := by
  exact SuperquartetCache.full_calls_closed t

theorem birth_calls_closed (t : ℕ) :
    birthCalls t = (t + 4).choose 4 + (t + 3).choose 4 := by
  exact SuperquartetCache.birth_calls_closed t

theorem death_calls_closed (t : ℕ) : deathCalls t + 1 = birthCalls t := by
  exact SuperquartetCache.death_calls_closed t

theorem recompute_calls_closed (t : ℕ) :
    recomputeCalls t = 2 * birthCalls t - 1 := by
  exact SuperquartetCache.recompute_calls_closed t

theorem uniform_normalized (q : Finset α) (hq : q.card = 4) :
    PositiveNormalized q (uniformWeight q) := by
  exact SuperquartetCache.uniform_normalized q hq

theorem signal_normalized (q r : Finset α) (hq : q.card = 4)
    (hrq : r ⊆ q) (hrc : r.card = 2) :
    PositiveNormalized q (signal q r) := by
  exact SuperquartetCache.signal_normalized q r hq hrq hrc

theorem disfavored_split (q p : Finset α) (hq : q.card = 4) (hp : p.card = 2) :
    ∃ r : Finset α, r ⊆ q ∧ r.card = 2 ∧ p ≠ r ∧ p ≠ q \ r := by
  exact SuperquartetCache.disfavored_split q p hq hp

theorem missing_quartet_changes_decision (S q p : Finset α)
    (asked : Finset (Finset α)) (hq : q ∈ quartets S) (hmiss : q ∉ asked)
    (hp : p ∈ S.powersetCard 2) :
    ∃ r : Finset α, r ⊆ q ∧ r.card = 2 ∧
      (∀ z : Finset α, z.card = 4 → PositiveNormalized z (changeOne q r z)) ∧
      (∀ z ∈ asked, ∀ s : Finset α, changeOne q r z s = uniformWeight z s) ∧
      aggregate (changeOne q r) S p < aggregate (changeOne q r) S r := by
  exact SuperquartetCache.missing_quartet_changes_decision S q p asked hq hmiss hp

theorem transcript_lower_bound (U S : Finset α) (xs : List (Move α))
    (asked : Finset (Finset α)) (h : LegalRun U S xs)
    (hc : S.card = xs.length + 4) (hd : DeterminesStages asked S xs) :
    birthCalls xs.length ≤ asked.card := by
  exact SuperquartetCache.transcript_lower_bound U S xs asked h hc hd

end SuperquartetCacheChallenge
