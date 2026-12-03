module

public import MismatchSurvival.Counting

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

theorem word_survival_exit (r k : ℕ) (baseMatches : ℕ → Bool) :
    wordSurvives r k baseMatches - wordSurvives r (k + 1) baseMatches =
      if stopsAt r k baseMatches then 1 else 0 := by
  exact MismatchSurvival.word_survival_exit r k baseMatches

theorem stopping_pattern_partition (r k : ℕ) (baseMatches : ℕ → Bool) :
    (if stopsAt r k baseMatches then (1 : ℝ) else 0) =
      ∑ A ∈ (Finset.range k).powersetCard r,
        if mismatchSet baseMatches k = A ∧ baseMatches k = false then 1 else 0 := by
  exact MismatchSurvival.stopping_pattern_partition r k baseMatches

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
    (hw : ∀ p ∈ S, 0 < w p) : dispersion S w = 0 ↔ (S : Set ℝ).Subsingleton := by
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

theorem raw_mass_nonneg {α : Type*} [Fintype α] (M : RawModel α)
    (n : ℕ) (z : RawWorld α n) : 0 ≤ rawMass M n z := by
  exact MismatchSurvival.raw_mass_nonneg M n z

theorem raw_mass_total {α : Type*} [Fintype α] [Nonempty α]
    (M : RawModel α) (n : ℕ) : (∑ z : RawWorld α n, rawMass M n z) = 1 := by
  exact MismatchSurvival.raw_mass_total M n

theorem actual_mask_distribution {α : Type*} [Fintype α] (M : RawModel α) (p : ℝ)
    (hrows : RawRows M p) (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range n)
    (suffix : List (α × α)) :
    (∑ z : RawWorld α n, rawMass M n z *
      (if actualMismatches M n z suffix = A then 1 else 0)) =
      p ^ (n - A.card) * (1 - p) ^ A.card := by
  exact MismatchSurvival.actual_mask_distribution M p hrows n A hA suffix

theorem actual_count_distribution {α : Type*} [Fintype α]
    (M : RawModel α) (p : ℝ) (hrows : RawRows M p) (n r : ℕ)
    (suffix : List (α × α)) :
    (∑ z : RawWorld α n, rawMass M n z *
      (if (actualMismatches M n z suffix).card = r then 1 else 0)) =
      ∑ A ∈ (Finset.range n).powersetCard r,
        p ^ (n - A.card) * (1 - p) ^ A.card := by
  exact MismatchSurvival.actual_count_distribution M p hrows n r suffix

theorem actual_exit_indicator {α : Type*} [Fintype α] (M : RawModel α)
    (r n : ℕ) (z : RawWorld α (n + 1)) (suffix : List (α × α)) :
    rawPrefixSurvives M r n z suffix - rawFullSurvives M r n z suffix =
      (if M.test n suffix z.1.1 z.1.2 then 0 else 1) *
        (if (actualMismatches M n z.2 (z.1 :: suffix)).card = r then 1 else 0) := by
  exact MismatchSurvival.actual_exit_indicator M r n z suffix

theorem actual_expected_exit {α : Type*} [Fintype α]
    (M : RawModel α) (p : ℝ) (hrows : RawRows M p) (r n : ℕ)
    (suffix : List (α × α)) :
    actualExpectedExit M r n suffix = prefixMass r n p := by
  exact MismatchSurvival.actual_expected_exit M p hrows r n suffix

theorem raw_offset_rows {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) :
    RawRows (rawOffsetModel P d fallback) (background α) := by
  exact MismatchSurvival.raw_offset_rows P d fallback

theorem raw_paired_rows {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (p : ℝ) (hp : ∀ i, matchProbability (P i) = p) :
    RawRows (rawPairedModel P) p := by
  exact MismatchSurvival.raw_paired_rows P p hp

theorem actual_offset_mismatches {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) (hd : 0 < d)
    (n : ℕ) (z : RawWorld α n) (suffix : List (α × α)) (hlen : d ≤ suffix.length) :
    actualMismatches (rawOffsetModel P d fallback) n z suffix =
      mismatchSet (offsetMatches (rawForward n z ++ suffix) d fallback) n := by
  exact MismatchSurvival.actual_offset_mismatches P d fallback hd n z suffix hlen

theorem actual_paired_mismatches {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (fallback : α) (n : ℕ) (z : RawWorld α n)
    (suffix : List (α × α)) :
    actualMismatches (rawPairedModel P) n z suffix =
      mismatchSet (pairedMatches (rawForward n z ++ suffix) fallback) n := by
  exact MismatchSurvival.actual_paired_mismatches P fallback n z suffix

theorem offset_word_exit {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) (hd : 0 < d)
    (r n : ℕ) (suffix : List (α × α)) (hlen : d ≤ suffix.length) :
    offsetWordExit P d fallback r n suffix = prefixMass r n (background α) := by
  exact MismatchSurvival.offset_word_exit P d fallback hd r n suffix hlen

theorem paired_word_exit {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (p : ℝ) (hp : ∀ i, matchProbability (P i) = p)
    (fallback : α) (r n : ℕ) (suffix : List (α × α)) :
    pairedWordExit P fallback r n suffix = prefixMass r n p := by
  exact MismatchSurvival.paired_word_exit P p hp fallback r n suffix

theorem averaged_actual_exit {α τ : Type*} [Fintype α] [Fintype τ]
    (M : RawModel α) (p : ℝ) (hrows : RawRows M p) (weight : τ → ℝ)
    (hweight : (∑ t : τ, weight t) = 1) (suffix : τ → List (α × α)) (r n : ℕ) :
    (∑ t : τ, weight t * actualExpectedExit M r n (suffix t)) = prefixMass r n p := by
  exact MismatchSurvival.averaged_actual_exit M p hrows weight hweight suffix r n

theorem actual_candidates_exit {α ι τ : Type*} [Fintype α] [Fintype τ]
    (U : Finset ι) (M : ι → RawModel α) (p : ι → ℝ)
    (hrows : ∀ i ∈ U, RawRows (M i) (p i)) (tailWeight : ι → τ → ℝ)
    (hweight : ∀ i ∈ U, (∑ t : τ, tailWeight i t) = 1)
    (suffix : ι → τ → List (α × α)) (r n : ℕ) (q : ℝ) :
    rawCandidateExit U M tailWeight suffix r n =
      expectedExit r n q 0 (U.image p) (fun x => ((U.filter (fun i => p i = x)).card : ℝ)) := by
  exact MismatchSurvival.actual_candidates_exit U M p hrows tailWeight hweight suffix r n q

theorem actual_candidates_transform {α ι τ : Type*} [Fintype α] [Fintype τ]
    (U : Finset ι) (M : ι → RawModel α) (p : ι → ℝ)
    (hrows : ∀ i ∈ U, RawRows (M i) (p i)) (tailWeight : ℕ → ι → τ → ℝ)
    (hweight : ∀ k i, i ∈ U → (∑ t : τ, tailWeight k i t) = 1)
    (suffix : ℕ → ι → τ → List (α × α)) (r n : ℕ) (q : ℝ) :
    rawCandidateTransform U M tailWeight suffix r q n =
      moment (U.image p)
        (filteredWeight r q (fun x => ((U.filter (fun i => p i = x)).card : ℝ))) n := by
  exact MismatchSurvival.actual_candidates_transform U M p hrows tailWeight hweight suffix r n q

theorem erased_word_eq_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (E : Finset (Fin k)) (x y : Fin k → α) :
    erasedWord E x = erasedWord E y ↔ wordMismatch x y ⊆ E := by
  exact MismatchSurvival.erased_word_eq_iff E x y

theorem projection_multiplicity {α : Type*} [DecidableEq α] {k : ℕ}
    (x y : Fin k → α) (j : ℕ) :
    (∑ E ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      if erasedWord E x = erasedWord E y then 1 else 0) =
    if (wordMismatch x y).card ≤ j then
      (k - (wordMismatch x y).card).choose (j - (wordMismatch x y).card) else 0 := by
  exact MismatchSurvival.projection_multiplicity x y j

theorem projection_statistics {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (j : ℕ) :
    projectionStatistic U x y j =
      ∑ d ∈ Finset.range (j + 1), (k - d).choose (j - d) * distanceHistogram U x y d := by
  exact MismatchSurvival.projection_statistics U x y j

theorem projection_last {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (j : ℕ) :
    projectionStatistic U x y j =
      (∑ d ∈ Finset.range j, (k - d).choose (j - d) * distanceHistogram U x y d) +
        distanceHistogram U x y j := by
  exact MismatchSurvival.projection_last U x y j

theorem triangular_profile_recovery {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (d : ℕ) :
    recoverProfile k (projectionStatistic U x y) d = distanceHistogram U x y d := by
  exact MismatchSurvival.triangular_profile_recovery U x y d

theorem survival_histogram_sum {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (r : ℕ) :
    finiteWordSurvival U x y r =
      ∑ d ∈ Finset.range (r + 1), distanceHistogram U x y d := by
  exact MismatchSurvival.survival_histogram_sum U x y r

theorem counted_survival_correct {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (r : ℕ) :
    recoveredSurvival U x y r = finiteWordSurvival U x y r := by
  exact MismatchSurvival.counted_survival_correct U x y r

theorem bucket_dot_correct {ι κ β : Type*} [DecidableEq β]
    (U : Finset ι) (V : Finset κ) (f : ι → β) (g : κ → β) :
    bucketDot U V f g = ∑ i ∈ U, ∑ j ∈ V, if f i = g j then 1 else 0 := by
  exact MismatchSurvival.bucket_dot_correct U V f g

theorem projection_buckets {α ι κ : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (V : Finset κ) (x : ι → Fin k → α) (y : κ → Fin k → α)
    (j : ℕ) :
    projectionStatistic (U ×ˢ V) (fun u => x u.1) (fun u => y u.2) j =
      ∑ E ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
        bucketDot U V (fun i => erasedWord E (x i)) (fun i => erasedWord E (y i)) := by
  exact MismatchSurvival.projection_buckets U V x y j

theorem word_mismatch_coordinates {α : Type*} [DecidableEq α] {k : ℕ}
    (x y : Fin k → α) (baseMatches : ℕ → Bool)
    (hmatch : ∀ i : Fin k, baseMatches i.val = decide (x i = y i)) :
    (wordMismatch x y).map ⟨Fin.val, Fin.val_injective⟩ = mismatchSet baseMatches k := by
  exact MismatchSurvival.word_mismatch_coordinates x y baseMatches hmatch

theorem counted_survival_matches {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (baseMatches : ι → ℕ → Bool) (r : ℕ)
    (hmatch : ∀ u ∈ U, ∀ i : Fin k, baseMatches u i.val = decide (x u i = y u i)) :
    (recoveredSurvival U x y r : ℝ) = ∑ u ∈ U, wordSurvives r k (baseMatches u) := by
  exact MismatchSurvival.counted_survival_matches U x y baseMatches r hmatch

theorem counted_expected_survival {α Ω ι : Type*} [DecidableEq α] {k : ℕ}
    (outcomes : Finset Ω) (U : Finset ι) (prob : Ω → ℝ)
    (x y : Ω → ι → Fin k → α) (baseMatches : Ω → ι → ℕ → Bool) (r : ℕ)
    (hmatch : ∀ ω ∈ outcomes, ∀ u ∈ U, ∀ i : Fin k,
      baseMatches ω u i.val = decide (x ω u i = y ω u i)) :
    (∑ ω ∈ outcomes, prob ω * (recoveredSurvival U (x ω) (y ω) r : ℝ)) =
      ∑ ω ∈ outcomes, prob ω * ∑ u ∈ U, wordSurvives r k (baseMatches ω u) := by
  exact MismatchSurvival.counted_expected_survival outcomes U prob x y baseMatches r hmatch

theorem counted_transform_matches {α Ω ι : Type*} [DecidableEq α]
    (outcomes : Finset Ω) (U : Finset ι) (prob : Ω → ℝ)
    (x y : (k : ℕ) → Ω → ι → Fin k → α)
    (baseMatches : Ω → ι → ℕ → Bool) (r n K : ℕ) (q : ℝ) (hK : n + r + 2 ≤ K)
    (hmatch : ∀ k, k ≤ K → ∀ ω ∈ outcomes, ∀ u ∈ U, ∀ i : Fin k,
      baseMatches ω u i.val = decide (x k ω u i = y k ω u i)) :
    transformedBins r q
      (fun k => ∑ ω ∈ outcomes, prob ω * (recoveredSurvival U (x k ω) (y k ω) r : ℝ)) n =
    transformedBins r q
      (fun k => ∑ ω ∈ outcomes, prob ω * ∑ u ∈ U, wordSurvives r k (baseMatches ω u)) n := by
  exact MismatchSurvival.counted_transform_matches outcomes U prob x y baseMatches r n K q hK hmatch

end MismatchSurvivalChallenge
