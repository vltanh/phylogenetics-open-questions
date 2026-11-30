module

public import Mathlib

@[expose] public section

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace MismatchSurvival

def background (α : Type*) [Fintype α] : ℝ := (Fintype.card α : ℝ)⁻¹

structure PairLaw (α : Type*) [Fintype α] where
  mass : α → α → ℝ
  nonneg : ∀ x y, 0 ≤ mass x y
  left : ∀ x, ∑ y : α, mass x y = background α
  right : ∀ y, ∑ x : α, mass x y = background α

def matchProbability {α : Type*} [Fintype α] (P : PairLaw α) : ℝ :=
  ∑ x : α, P.mass x x

def mark {α : Type*} [DecidableEq α] : Bool → α → α → ℝ
  | true, x, y => if x = y then 1 else 0
  | false, x, y => if x = y then 0 else 1

structure Step (α : Type*) where
  weight : List (α × α) → α → α → ℝ
  total : ℝ

def Balanced {α : Type*} [Fintype α] (K : Step α) : Prop :=
  ∀ suffix, ∑ x : α, ∑ y : α, K.weight suffix x y = K.total

/-- Sum over independent site-pairs, exposed in decreasing coordinate order.  The suffix
stores previously exposed higher-coordinate pairs.  The functions `weight` are original
site probabilities times event indicators; they are not conditional fitted distributions. -/
def run {α : Type*} [Fintype α] : List (Step α) → List (α × α) → ℝ
  | [], _ => 1
  | K :: Ks, suffix =>
      ∑ x : α, ∑ y : α, K.weight suffix x y * run Ks ((x, y) :: suffix)

def foreign {α : Type*} [Fintype α] [DecidableEq α] (P : PairLaw α)
    (target : List (α × α) → α) (b : Bool) : Step α where
  weight suffix x y := P.mass x y * mark b x (target suffix)
  total := if b then background α else 1 - background α

def paired {α : Type*} [Fintype α] [DecidableEq α] (P : PairLaw α)
    (b : Bool) : Step α where
  weight _ x y := P.mass x y * mark b x y
  total := if b then matchProbability P else 1 - matchProbability P

def plain {α : Type*} [Fintype α] (P : PairLaw α) : Step α where
  weight _ x y := P.mass x y
  total := 1

/-- Complete finite assignments to the sites, in their exposure order. -/
def sequenceWeight {α : Type*} : (Ks : List (Step α)) →
    (Fin Ks.length → α × α) → List (α × α) → ℝ
  | [], _, _ => 1
  | K :: Ks, z, suffix =>
      K.weight suffix (z 0).1 (z 0).2 *
        sequenceWeight Ks (fun i => z i.succ) (z 0 :: suffix)

/-- The target at positive offset d is d-1 places into the already exposed suffix.
Valid word windows provide the required trailing coordinates, so fallback is never used. -/
def offsetTarget {α : Type*} (d : ℕ) (fallback : α) (suffix : List (α × α)) : α :=
  (suffix.getD (d - 1) (fallback, fallback)).2

def coordinateSuffix {α : Type*} (z : ℕ → α × α) (i len : ℕ) : List (α × α) :=
  List.ofFn (fun j : Fin len => z (i + j.val))

def offsetProgram {α : Type*} [Fintype α] [DecidableEq α]
    (sites : List (PairLaw α × Option Bool)) (d : ℕ) (fallback : α) : List (Step α) :=
  sites.map fun z => match z.2 with
    | none => plain z.1
    | some b => foreign z.1 (offsetTarget d fallback) b

def flagWeight (q : ℝ) : Option Bool → ℝ
  | none => 1
  | some true => q
  | some false => 1 - q

def patternProgram {α : Type*} (K : ℕ → Bool → Step α) (N : ℕ)
    (A : Finset ℕ) : List (Step α) :=
  K N false :: (List.range N).reverse.map (fun i => K i (decide (i ∉ A)))

def prefixEventMass {α : Type*} [Fintype α] (K : ℕ → Bool → Step α)
    (r n : ℕ) (suffix : List (α × α)) : ℝ :=
  ∑ A ∈ (Finset.range (n + r)).powersetCard r,
    run (patternProgram K (n + r) A) suffix

def mismatchSet (matches : ℕ → Bool) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun i => matches i = false)

def wordSurvives (r k : ℕ) (matches : ℕ → Bool) : ℝ :=
  if (mismatchSet matches k).card ≤ r then 1 else 0

def stopsAt (r k : ℕ) (matches : ℕ → Bool) : Prop :=
  (mismatchSet matches k).card = r ∧ matches k = false

def swapLaw {α : Type*} [Fintype α] (P : PairLaw α) : PairLaw α where
  mass x y := P.mass y x
  nonneg x y := P.nonneg y x
  left := P.right
  right := P.left

/-- A fixed universe of candidate word-start pairs is used at every tested length. -/
noncomputable def survival {ι : Type*} (U : Finset ι) (length : ι → ℕ) (k : ℕ) : ℝ := by
  classical
  exact ∑ i ∈ U, if k ≤ length i then 1 else 0

noncomputable def histogram {ι : Type*} (U : Finset ι) (length : ι → ℕ) (k : ℕ) : ℝ := by
  classical
  exact ∑ i ∈ U, if length i = k then 1 else 0

noncomputable def expectedSurvival {Ω ι : Type*} (outcomes : Finset Ω)
    (probability : Ω → ℝ) (U : Finset ι) (length : Ω → ι → ℕ) (k : ℕ) : ℝ :=
  ∑ z ∈ outcomes, probability z * survival U (length z) k

/-- The probability of exactly r mismatches in the first n+r comparisons and one more
mismatch at the next comparison, obtained by enumerating the mismatch-position sets. -/
def prefixMass (r n : ℕ) (p : ℝ) : ℝ :=
  ∑ A ∈ (Finset.range (n + r)).powersetCard r,
    p ^ (n + r - A.card) * (1 - p) ^ (A.card + 1)

def normalizer (r n : ℕ) : ℝ := ((n + r).choose r : ℝ)

def moment (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ S, w p * p ^ n

def rawWeight (r : ℕ) (w : ℝ → ℝ) (p : ℝ) : ℝ :=
  w p * (1 - p) ^ (r + 1)

def filteredWeight (r : ℕ) (q : ℝ) (w : ℝ → ℝ) (p : ℝ) : ℝ :=
  w p * (1 - p) ^ (r + 1) * (p - q)

def expectedExit (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) : ℝ :=
  b * prefixMass r n q + ∑ p ∈ S, w p * prefixMass r n p

def normalized (r : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  b * (1 - q) ^ (r + 1) * q ^ n + moment S (rawWeight r w) n

def transformed (r : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  normalized r q b S w (n + 1) - q * normalized r q b S w n

def normalizedBins (r : ℕ) (bins : ℕ → ℝ) (n : ℕ) : ℝ :=
  (bins (n + r) - bins (n + r + 1)) / normalizer r n

def transformedBins (r : ℕ) (q : ℝ) (bins : ℕ → ℝ) (n : ℕ) : ℝ :=
  normalizedBins r bins (n + 1) - q * normalizedBins r bins n

noncomputable def masked (S : Finset ℝ) (w : ℝ → ℝ) (p : ℝ) : ℝ := by
  classical
  exact if p ∈ S then w p else 0

def dispersion (S : Finset ℝ) (w : ℝ → ℝ) : ℝ :=
  moment S w 0 * moment S w 2 - moment S w 1 ^ 2

def pairEnergy (S : Finset ℝ) (w : ℝ → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, w x * w y * (x - y) ^ 2

end MismatchSurvival
-- END SHARED DEFINITIONS

namespace MismatchSurvivalChallenge

open MismatchSurvival

theorem foreign_balanced {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : PairLaw α) (target : List (α × α) → α) (b : Bool) :
    Balanced (foreign P target b) := by
  sorry

theorem paired_balanced {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : PairLaw α) (b : Bool) : Balanced (paired P b) := by
  sorry

theorem plain_balanced {α : Type*} [Fintype α] [Nonempty α] (P : PairLaw α) :
    Balanced (plain P) := by
  sorry

theorem run_product {α : Type*} [Fintype α] (Ks : List (Step α))
    (hK : ∀ K ∈ Ks, Balanced K) (suffix : List (α × α)) :
    run Ks suffix = (Ks.map Step.total).prod := by
  sorry

theorem run_expansion {α : Type*} [Fintype α] (Ks : List (Step α))
    (suffix : List (α × α)) :
    run Ks suffix = ∑ z : Fin Ks.length → α × α, sequenceWeight Ks z suffix := by
  sorry

theorem coordinate_suffix_cons {α : Type*} (z : ℕ → α × α) (i len : ℕ) :
    coordinateSuffix z i (len + 1) = z i :: coordinateSuffix z (i + 1) len := by
  sorry

theorem offset_target_coordinate {α : Type*} (z : ℕ → α × α) (i len d : ℕ)
    (fallback : α) (hd : 0 < d) (hlen : d ≤ len) :
    offsetTarget d fallback (coordinateSuffix z (i + 1) len) = (z (i + d)).2 := by
  sorry

theorem offset_sequence_sum {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (sites : List (PairLaw α × Option Bool)) (d : ℕ) (fallback : α)
    (suffix : List (α × α)) :
    (∑ z : Fin (offsetProgram sites d fallback).length → α × α,
      sequenceWeight (offsetProgram sites d fallback) z suffix) =
      (sites.map (fun z => flagWeight (background α) z.2)).prod := by
  sorry

theorem pattern_program_law {α : Type*} [Fintype α]
    (K : ℕ → Bool → Step α) (N : ℕ) (A : Finset ℕ) (p : ℝ)
    (hA : A ⊆ Finset.range N)
    (hb : ∀ i ≤ N, ∀ b, Balanced (K i b))
    (ht : ∀ i ≤ N, ∀ b, (K i b).total = if b then p else 1 - p)
    (suffix : List (α × α)) :
    run (patternProgram K N A) suffix =
      p ^ (N - A.card) * (1 - p) ^ (A.card + 1) := by
  sorry

theorem foreign_prefix_event {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (r n d : ℕ) (fallback : α) (suffix : List (α × α)) :
    prefixEventMass (fun i b => foreign (P i) (offsetTarget d fallback) b) r n suffix =
      prefixMass r n (background α) := by
  sorry

theorem paired_prefix_event {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (r n : ℕ) (p : ℝ)
    (hp : ∀ i ≤ n + r, matchProbability (P i) = p) (suffix : List (α × α)) :
    prefixEventMass (fun i b => paired (P i) b) r n suffix = prefixMass r n p := by
  sorry

theorem word_survival_exit (r k : ℕ) (matches : ℕ → Bool) :
    wordSurvives r k matches - wordSurvives r (k + 1) matches =
      if stopsAt r k matches then 1 else 0 := by
  sorry

theorem stopping_pattern_partition (r k : ℕ) (matches : ℕ → Bool) :
    (if stopsAt r k matches then (1 : ℝ) else 0) =
      ∑ A ∈ (Finset.range k).powersetCard r,
        if mismatchSet matches k = A ∧ matches k = false then 1 else 0 := by
  sorry

theorem survival_difference {ι : Type*} (U : Finset ι) (length : ι → ℕ) (k : ℕ) :
    survival U length k - survival U length (k + 1) = histogram U length k := by
  sorry

theorem expected_survival_difference {Ω ι : Type*} (outcomes : Finset Ω)
    (probability : Ω → ℝ) (U : Finset ι) (length : Ω → ι → ℕ) (k : ℕ) :
    expectedSurvival outcomes probability U length k -
        expectedSurvival outcomes probability U length (k + 1) =
      ∑ i ∈ U, ∑ z ∈ outcomes, probability z * (if length z i = k then 1 else 0) := by
  sorry

theorem group_candidate_rates {ι : Type*} (U : Finset ι) (p : ι → ℝ) (f : ℝ → ℝ) :
    (∑ i ∈ U, f (p i)) =
      ∑ x ∈ U.image p, ((U.filter (fun i => p i = x)).card : ℝ) * f x := by
  sorry

theorem prefix_mass_formula (r n : ℕ) (p : ℝ) :
    prefixMass r n p = normalizer r n * (1 - p) ^ (r + 1) * p ^ n := by
  sorry

theorem normalizer_pos (r n : ℕ) : 0 < normalizer r n := by
  sorry

theorem expected_exit_factor (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) :
    expectedExit r n q b S w = normalizer r n * normalized r q b S w n := by
  sorry

theorem observation_transform (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    (bins : ℕ → ℝ)
    (h0 : bins (n + r) - bins (n + r + 1) = expectedExit r n q b S w)
    (h1 : bins (n + 1 + r) - bins (n + 1 + r + 1) =
      expectedExit r (n + 1) q b S w) :
    transformedBins r q bins n = moment S (filteredWeight r q w) n := by
  sorry

theorem transform_is_moment (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) :
    transformed r q b S w n = moment S (filteredWeight r q w) n := by
  sorry

theorem finite_mixture_identifiability (s : ℕ) (S T : Finset ℝ) (w v : ℝ → ℝ)
    (hS : S.card ≤ s) (hT : T.card ≤ s)
    (h : ∀ n, n < 2 * s → moment S w n = moment T v n) :
    ∀ p ∈ S ∪ T, masked S w p = masked T v p := by
  sorry

theorem survival_mixture_identifiability (r s : ℕ) (q b c : ℝ) (S T : Finset ℝ)
    (w v : ℝ → ℝ) (hS : S.card ≤ s) (hT : T.card ≤ s)
    (h : ∀ n, n < 2 * s → transformed r q b S w n = transformed r q c T v n)
    (hend : ∀ p ∈ S ∪ T, p ≠ 1 ∧ p ≠ q) :
    ∀ p ∈ S ∪ T, masked S w p = masked T v p := by
  sorry

theorem filtered_endpoints (r : ℕ) (q : ℝ) (w : ℝ → ℝ) :
    filteredWeight r q w q = 0 ∧ filteredWeight r q w 1 = 0 := by
  sorry

theorem endpoint_recovery (r : ℕ) (q b perfect total : ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    (hq : q ≠ 1) (hN : total = b + perfect + moment S w 0) :
    (normalized r q b S w 0 - moment S (rawWeight r w) 0) /
        (1 - q) ^ (r + 1) = b ∧
      total - b - moment S w 0 = perfect := by
  sorry

theorem dispersion_identity (S : Finset ℝ) (w : ℝ → ℝ) :
    pairEnergy S w = 2 * dispersion S w := by
  sorry

theorem dispersion_zero_iff (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ p ∈ S, 0 < w p) : dispersion S w = 0 ↔ S.Subsingleton := by
  sorry

theorem moment_logconvex (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hp : ∀ p ∈ S, 0 ≤ p) :
    moment S w (n + 1) ^ 2 ≤ moment S w n * moment S w (n + 2) := by
  sorry

theorem ratio_increasing (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hp : ∀ p ∈ S, 0 ≤ p)
    (h0 : 0 < moment S w n) (h1 : 0 < moment S w (n + 1)) :
    moment S w (n + 1) / moment S w n ≤
      moment S w (n + 2) / moment S w (n + 1) := by
  sorry

theorem single_rate_recovery (r : ℕ) (q b p : ℝ) (w : ℝ → ℝ)
    (hw : 0 < w p) (hqp : q < p) (hp : p < 1) :
    transformed r q b {p} w 1 / transformed r q b {p} w 0 = p := by
  sorry

theorem single_amplitude_recovery (r : ℕ) (q b p : ℝ) (w : ℝ → ℝ)
    (hp1 : p ≠ 1) (hpq : p ≠ q) :
    transformed r q b {p} w 0 / ((1 - p) ^ (r + 1) * (p - q)) = w p := by
  sorry

theorem ratio_error_bound (p u0 u1 v0 e0 e1 : ℝ)
    (hp : 0 ≤ p) (hv : 0 < v0 - e0) (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (h0 : |u0 - v0| ≤ e0) (h1 : |u1 - p * v0| ≤ e1) :
    |u1 / u0 - p| ≤ (e1 + p * e0) / (v0 - e0) := by
  sorry

end MismatchSurvivalChallenge
