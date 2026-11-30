module

public import MismatchSurvival.Main

@[expose] public section

open scoped BigOperators

namespace MismatchSurvivalChallenge

open MismatchSurvival

theorem foreign_balanced {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : PairLaw α) (target : List (α × α) → α) (b : Bool) :
    Balanced (foreign P target b) := by
  exact MismatchSurvival.foreign_balanced P target b

theorem paired_balanced {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : PairLaw α) (b : Bool) : Balanced (paired P b) := by
  exact MismatchSurvival.paired_balanced P b

theorem plain_balanced {α : Type*} [Fintype α] [Nonempty α] (P : PairLaw α) :
    Balanced (plain P) := by
  exact MismatchSurvival.plain_balanced P

theorem run_product {α : Type*} [Fintype α] (Ks : List (Step α))
    (hK : ∀ K ∈ Ks, Balanced K) (suffix : List (α × α)) :
    run Ks suffix = (Ks.map Step.total).prod := by
  exact MismatchSurvival.run_product Ks hK suffix

theorem run_expansion {α : Type*} [Fintype α] (Ks : List (Step α))
    (suffix : List (α × α)) :
    run Ks suffix = ∑ z : Fin Ks.length → α × α, sequenceWeight Ks z suffix := by
  exact MismatchSurvival.run_expansion Ks suffix

theorem coordinate_suffix_cons {α : Type*} (z : ℕ → α × α) (i len : ℕ) :
    coordinateSuffix z i (len + 1) = z i :: coordinateSuffix z (i + 1) len := by
  exact MismatchSurvival.coordinate_suffix_cons z i len

theorem offset_target_coordinate {α : Type*} (z : ℕ → α × α) (i len d : ℕ)
    (fallback : α) (hd : 0 < d) (hlen : d ≤ len) :
    offsetTarget d fallback (coordinateSuffix z (i + 1) len) = (z (i + d)).2 := by
  exact MismatchSurvival.offset_target_coordinate z i len d fallback hd hlen

theorem offset_sequence_sum {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (sites : List (PairLaw α × Option Bool)) (d : ℕ) (fallback : α)
    (suffix : List (α × α)) :
    (∑ z : Fin (offsetProgram sites d fallback).length → α × α,
      sequenceWeight (offsetProgram sites d fallback) z suffix) =
      (sites.map (fun z => flagWeight (background α) z.2)).prod := by
  exact MismatchSurvival.offset_sequence_sum sites d fallback suffix

theorem pattern_program_law {α : Type*} [Fintype α]
    (K : ℕ → Bool → Step α) (N : ℕ) (A : Finset ℕ) (p : ℝ)
    (hA : A ⊆ Finset.range N)
    (hb : ∀ i ≤ N, ∀ b, Balanced (K i b))
    (ht : ∀ i ≤ N, ∀ b, (K i b).total = if b then p else 1 - p)
    (suffix : List (α × α)) :
    run (patternProgram K N A) suffix =
      p ^ (N - A.card) * (1 - p) ^ (A.card + 1) := by
  exact MismatchSurvival.pattern_program_law K N A p hA hb ht suffix

theorem foreign_prefix_event {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (r n d : ℕ) (fallback : α) (suffix : List (α × α)) :
    prefixEventMass (fun i b => foreign (P i) (offsetTarget d fallback) b) r n suffix =
      prefixMass r n (background α) := by
  exact MismatchSurvival.foreign_prefix_event P r n d fallback suffix

theorem paired_prefix_event {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (r n : ℕ) (p : ℝ)
    (hp : ∀ i ≤ n + r, matchProbability (P i) = p) (suffix : List (α × α)) :
    prefixEventMass (fun i b => paired (P i) b) r n suffix = prefixMass r n p := by
  exact MismatchSurvival.paired_prefix_event P r n p hp suffix

theorem word_survival_exit (r k : ℕ) (matches : ℕ → Bool) :
    wordSurvives r k matches - wordSurvives r (k + 1) matches =
      if stopsAt r k matches then 1 else 0 := by
  exact MismatchSurvival.word_survival_exit r k matches

theorem stopping_pattern_partition (r k : ℕ) (matches : ℕ → Bool) :
    (if stopsAt r k matches then (1 : ℝ) else 0) =
      ∑ A ∈ (Finset.range k).powersetCard r,
        if mismatchSet matches k = A ∧ matches k = false then 1 else 0 := by
  exact MismatchSurvival.stopping_pattern_partition r k matches

theorem survival_difference {ι : Type*} (U : Finset ι) (length : ι → ℕ) (k : ℕ) :
    survival U length k - survival U length (k + 1) = histogram U length k := by
  exact MismatchSurvival.survival_difference U length k

theorem expected_survival_difference {Ω ι : Type*} (outcomes : Finset Ω)
    (probability : Ω → ℝ) (U : Finset ι) (length : Ω → ι → ℕ) (k : ℕ) :
    expectedSurvival outcomes probability U length k -
        expectedSurvival outcomes probability U length (k + 1) =
      ∑ i ∈ U, ∑ z ∈ outcomes, probability z * (if length z i = k then 1 else 0) := by
  exact MismatchSurvival.expected_survival_difference outcomes probability U length k

theorem group_candidate_rates {ι : Type*} (U : Finset ι) (p : ι → ℝ) (f : ℝ → ℝ) :
    (∑ i ∈ U, f (p i)) =
      ∑ x ∈ U.image p, ((U.filter (fun i => p i = x)).card : ℝ) * f x := by
  exact MismatchSurvival.group_candidate_rates U p f

theorem prefix_mass_formula (r n : ℕ) (p : ℝ) :
    prefixMass r n p = normalizer r n * (1 - p) ^ (r + 1) * p ^ n := by
  exact MismatchSurvival.prefix_mass_formula r n p

theorem normalizer_pos (r n : ℕ) : 0 < normalizer r n := by
  exact MismatchSurvival.normalizer_pos r n

theorem expected_exit_factor (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) :
    expectedExit r n q b S w = normalizer r n * normalized r q b S w n := by
  exact MismatchSurvival.expected_exit_factor r n q b S w

theorem observation_transform (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    (bins : ℕ → ℝ)
    (h0 : bins (n + r) - bins (n + r + 1) = expectedExit r n q b S w)
    (h1 : bins (n + 1 + r) - bins (n + 1 + r + 1) =
      expectedExit r (n + 1) q b S w) :
    transformedBins r q bins n = moment S (filteredWeight r q w) n := by
  exact MismatchSurvival.observation_transform r n q b S w bins h0 h1

theorem transform_is_moment (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) :
    transformed r q b S w n = moment S (filteredWeight r q w) n := by
  exact MismatchSurvival.transform_is_moment r n q b S w

theorem finite_mixture_identifiability (s : ℕ) (S T : Finset ℝ) (w v : ℝ → ℝ)
    (hS : S.card ≤ s) (hT : T.card ≤ s)
    (h : ∀ n, n < 2 * s → moment S w n = moment T v n) :
    ∀ p ∈ S ∪ T, masked S w p = masked T v p := by
  exact MismatchSurvival.finite_mixture_identifiability s S T w v hS hT h

theorem survival_mixture_identifiability (r s : ℕ) (q b c : ℝ) (S T : Finset ℝ)
    (w v : ℝ → ℝ) (hS : S.card ≤ s) (hT : T.card ≤ s)
    (h : ∀ n, n < 2 * s → transformed r q b S w n = transformed r q c T v n)
    (hend : ∀ p ∈ S ∪ T, p ≠ 1 ∧ p ≠ q) :
    ∀ p ∈ S ∪ T, masked S w p = masked T v p := by
  exact MismatchSurvival.survival_mixture_identifiability r s q b c S T w v hS hT h hend

theorem filtered_endpoints (r : ℕ) (q : ℝ) (w : ℝ → ℝ) :
    filteredWeight r q w q = 0 ∧ filteredWeight r q w 1 = 0 := by
  exact MismatchSurvival.filtered_endpoints r q w

theorem endpoint_recovery (r : ℕ) (q b perfect total : ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    (hq : q ≠ 1) (hN : total = b + perfect + moment S w 0) :
    (normalized r q b S w 0 - moment S (rawWeight r w) 0) /
        (1 - q) ^ (r + 1) = b ∧
      total - b - moment S w 0 = perfect := by
  exact MismatchSurvival.endpoint_recovery r q b perfect total S w hq hN

theorem dispersion_identity (S : Finset ℝ) (w : ℝ → ℝ) :
    pairEnergy S w = 2 * dispersion S w := by
  exact MismatchSurvival.dispersion_identity S w

theorem dispersion_zero_iff (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ p ∈ S, 0 < w p) : dispersion S w = 0 ↔ S.Subsingleton := by
  exact MismatchSurvival.dispersion_zero_iff S w hw

theorem moment_logconvex (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hp : ∀ p ∈ S, 0 ≤ p) :
    moment S w (n + 1) ^ 2 ≤ moment S w n * moment S w (n + 2) := by
  exact MismatchSurvival.moment_logconvex S w n hw hp

theorem ratio_increasing (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hp : ∀ p ∈ S, 0 ≤ p)
    (h0 : 0 < moment S w n) (h1 : 0 < moment S w (n + 1)) :
    moment S w (n + 1) / moment S w n ≤
      moment S w (n + 2) / moment S w (n + 1) := by
  exact MismatchSurvival.ratio_increasing S w n hw hp h0 h1

theorem single_rate_recovery (r : ℕ) (q b p : ℝ) (w : ℝ → ℝ)
    (hw : 0 < w p) (hqp : q < p) (hp : p < 1) :
    transformed r q b {p} w 1 / transformed r q b {p} w 0 = p := by
  exact MismatchSurvival.single_rate_recovery r q b p w hw hqp hp

theorem single_amplitude_recovery (r : ℕ) (q b p : ℝ) (w : ℝ → ℝ)
    (hp1 : p ≠ 1) (hpq : p ≠ q) :
    transformed r q b {p} w 0 / ((1 - p) ^ (r + 1) * (p - q)) = w p := by
  exact MismatchSurvival.single_amplitude_recovery r q b p w hp1 hpq

theorem ratio_error_bound (p u0 u1 v0 e0 e1 : ℝ)
    (hp : 0 ≤ p) (hv : 0 < v0 - e0) (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (h0 : |u0 - v0| ≤ e0) (h1 : |u1 - p * v0| ≤ e1) :
    |u1 / u0 - p| ≤ (e1 + p * e0) / (v0 - e0) := by
  exact MismatchSurvival.ratio_error_bound p u0 u1 v0 e0 e1 hp hv he0 he1 h0 h1

end MismatchSurvivalChallenge
