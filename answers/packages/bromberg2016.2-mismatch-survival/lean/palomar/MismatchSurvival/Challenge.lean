module

public import Mathlib

@[expose] public section

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
noncomputable section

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

def mismatchSet (baseMatches : ℕ → Bool) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun i => baseMatches i = false)

def wordSurvives (r k : ℕ) (baseMatches : ℕ → Bool) : ℝ :=
  if (mismatchSet baseMatches k).card ≤ r then 1 else 0

def stopsAt (r k : ℕ) (baseMatches : ℕ → Bool) : Prop :=
  (mismatchSet baseMatches k).card = r ∧ baseMatches k = false
instance (r k : ℕ) (baseMatches : ℕ → Bool) : Decidable (stopsAt r k baseMatches) :=
  inferInstanceAs (Decidable ((mismatchSet baseMatches k).card = r ∧ baseMatches k = false))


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

namespace MismatchSurvival

-- BEGIN ASSEMBLY DEFINITIONS
universe u

abbrev RawWorld (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => (α × α) × RawWorld α n

noncomputable instance rawWorldFintype (α : Type*) [Fintype α] (n : ℕ) :
    Fintype (RawWorld α n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
      letI : Fintype (RawWorld α n) := ih
      exact inferInstanceAs (Fintype ((α × α) × RawWorld α n))

structure RawModel (α : Type*) [Fintype α] where
  law : ℕ → PairLaw α
  test : ℕ → List (α × α) → α → α → Bool

def RawRows {α : Type*} [Fintype α] (M : RawModel α) (p : ℝ) : Prop :=
  ∀ i suffix,
    (∑ x : α, ∑ y : α, (M.law i).mass x y *
      (if M.test i suffix x y then 1 else 0)) = p ∧
    (∑ x : α, ∑ y : α, (M.law i).mass x y *
      (if M.test i suffix x y then 0 else 1)) = 1 - p

def rawMass {α : Type*} [Fintype α] (M : RawModel α) :
    (n : ℕ) → RawWorld α n → ℝ
  | 0, _ => 1
  | n + 1, z => (M.law n).mass z.1.1 z.1.2 * rawMass M n z.2

def actualMismatches {α : Type*} [Fintype α] (M : RawModel α) :
    (n : ℕ) → RawWorld α n → List (α × α) → Finset ℕ
  | 0, _, _ => ∅
  | n + 1, z, suffix =>
      let previous := actualMismatches M n z.2 (z.1 :: suffix)
      if M.test n suffix z.1.1 z.1.2 then previous else insert n previous

def rawPrefixSurvives {α : Type*} [Fintype α] (M : RawModel α)
    (r n : ℕ) (z : RawWorld α (n + 1)) (suffix : List (α × α)) : ℝ :=
  if (actualMismatches M n z.2 (z.1 :: suffix)).card ≤ r then 1 else 0

def rawFullSurvives {α : Type*} [Fintype α] (M : RawModel α)
    (r n : ℕ) (z : RawWorld α (n + 1)) (suffix : List (α × α)) : ℝ :=
  if (actualMismatches M (n + 1) z suffix).card ≤ r then 1 else 0

noncomputable def actualExpectedExit {α : Type*} [Fintype α] (M : RawModel α)
    (r n : ℕ) (suffix : List (α × α)) : ℝ :=
  ∑ z : RawWorld α (n + r + 1), rawMass M (n + r + 1) z *
    (rawPrefixSurvives M r (n + r) z suffix - rawFullSurvives M r (n + r) z suffix)

def rawOffsetModel {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) : RawModel α where
  law := P
  test _ suffix x _ := decide (x = offsetTarget d fallback suffix)

def rawPairedModel {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) : RawModel α where
  law := P
  test _ _ x y := decide (x = y)

def rawForward {α : Type*} : (n : ℕ) → RawWorld α n → List (α × α)
  | 0, _ => []
  | n + 1, z => rawForward n z.2 ++ [z.1]

def offsetMatches {α : Type*} [DecidableEq α]
    (word : List (α × α)) (d : ℕ) (fallback : α) (i : ℕ) : Bool :=
  decide ((word.getD i (fallback, fallback)).1 =
    (word.getD (i + d) (fallback, fallback)).2)

def pairedMatches {α : Type*} [DecidableEq α]
    (word : List (α × α)) (fallback : α) (i : ℕ) : Bool :=
  decide ((word.getD i (fallback, fallback)).1 =
    (word.getD i (fallback, fallback)).2)

noncomputable def offsetWordExit {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) (r n : ℕ)
    (suffix : List (α × α)) : ℝ :=
  ∑ z : RawWorld α (n + r + 1), rawMass (rawOffsetModel P d fallback) (n + r + 1) z *
    (wordSurvives r (n + r) (offsetMatches (rawForward (n + r + 1) z ++ suffix) d fallback) -
      wordSurvives r (n + r + 1) (offsetMatches (rawForward (n + r + 1) z ++ suffix) d fallback))

noncomputable def pairedWordExit {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (fallback : α) (r n : ℕ)
    (suffix : List (α × α)) : ℝ :=
  ∑ z : RawWorld α (n + r + 1), rawMass (rawPairedModel P) (n + r + 1) z *
    (wordSurvives r (n + r) (pairedMatches (rawForward (n + r + 1) z ++ suffix) fallback) -
      wordSurvives r (n + r + 1) (pairedMatches (rawForward (n + r + 1) z ++ suffix) fallback))

noncomputable def rawCandidateExit {α ι τ : Type*} [Fintype α] [Fintype τ]
    (U : Finset ι) (M : ι → RawModel α) (tailWeight : ι → τ → ℝ)
    (suffix : ι → τ → List (α × α)) (r n : ℕ) : ℝ :=
  ∑ i ∈ U, ∑ t : τ, tailWeight i t * actualExpectedExit (M i) r n (suffix i t)

noncomputable def rawCandidateTransform {α ι τ : Type*} [Fintype α] [Fintype τ]
    (U : Finset ι) (M : ι → RawModel α) (tailWeight : ℕ → ι → τ → ℝ)
    (suffix : ℕ → ι → τ → List (α × α)) (r : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  rawCandidateExit U M (tailWeight (n + 1)) (suffix (n + 1)) r (n + 1) / normalizer r (n + 1) -
    q * (rawCandidateExit U M (tailWeight n) (suffix n) r n / normalizer r n)
-- END ASSEMBLY DEFINITIONS

-- BEGIN COUNTING DEFINITIONS
def wordMismatch {α : Type*} [DecidableEq α] {k : ℕ}
    (x y : Fin k → α) : Finset (Fin k) :=
  Finset.univ.filter fun i => x i ≠ y i

def erasedWord {α : Type*} {k : ℕ} (E : Finset (Fin k))
    (x : Fin k → α) : Fin k → Option α :=
  fun i => if i ∈ E then none else some (x i)

noncomputable def projectionStatistic {α ι : Type*} [DecidableEq α]
    {k : ℕ} (U : Finset ι) (x y : ι → Fin k → α) (j : ℕ) : ℕ := by
  classical
  exact ∑ E ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
    ∑ u ∈ U, if erasedWord E (x u) = erasedWord E (y u) then 1 else 0

def distanceHistogram {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (d : ℕ) : ℕ :=
  ∑ u ∈ U, if (wordMismatch (x u) (y u)).card = d then 1 else 0

def finiteWordSurvival {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (r : ℕ) : ℕ :=
  ∑ u ∈ U, if (wordMismatch (x u) (y u)).card ≤ r then 1 else 0

def recoverProfile (k : ℕ) (A : ℕ → ℕ) (d : ℕ) : ℕ :=
  A d - ∑ h : Fin d, (k - h.val).choose (d - h.val) * recoverProfile k A h.val
termination_by d
decreasing_by omega

noncomputable def recoveredSurvival {α ι : Type*} [DecidableEq α]
    {k : ℕ} (U : Finset ι) (x y : ι → Fin k → α) (r : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (r + 1), recoverProfile k (projectionStatistic U x y) d

noncomputable def bucketCount {ι β : Type*} (U : Finset ι) (key : ι → β) (b : β) : ℕ := by
  classical
  exact ∑ i ∈ U, if key i = b then 1 else 0

noncomputable def bucketDot {ι κ β : Type*}
    (U : Finset ι) (V : Finset κ) (f : ι → β) (g : κ → β) : ℕ := by
  classical
  exact ∑ b ∈ U.image f ∪ V.image g, bucketCount U f b * bucketCount V g b
-- END COUNTING DEFINITIONS

end MismatchSurvival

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

theorem word_survival_exit (r k : ℕ) (baseMatches : ℕ → Bool) :
    wordSurvives r k baseMatches - wordSurvives r (k + 1) baseMatches =
      if stopsAt r k baseMatches then 1 else 0 := by
  sorry

theorem stopping_pattern_partition (r k : ℕ) (baseMatches : ℕ → Bool) :
    (if stopsAt r k baseMatches then (1 : ℝ) else 0) =
      ∑ A ∈ (Finset.range k).powersetCard r,
        if mismatchSet baseMatches k = A ∧ baseMatches k = false then 1 else 0 := by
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
    (hw : ∀ p ∈ S, 0 < w p) : dispersion S w = 0 ↔ (S : Set ℝ).Subsingleton := by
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

theorem raw_mass_nonneg {α : Type*} [Fintype α] (M : RawModel α)
    (n : ℕ) (z : RawWorld α n) : 0 ≤ rawMass M n z := by
  sorry

theorem raw_mass_total {α : Type*} [Fintype α] [Nonempty α]
    (M : RawModel α) (n : ℕ) : (∑ z : RawWorld α n, rawMass M n z) = 1 := by
  sorry

theorem actual_mask_distribution {α : Type*} [Fintype α] (M : RawModel α) (p : ℝ)
    (hrows : RawRows M p) (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range n)
    (suffix : List (α × α)) :
    (∑ z : RawWorld α n, rawMass M n z *
      (if actualMismatches M n z suffix = A then 1 else 0)) =
      p ^ (n - A.card) * (1 - p) ^ A.card := by
  sorry

theorem actual_count_distribution {α : Type*} [Fintype α]
    (M : RawModel α) (p : ℝ) (hrows : RawRows M p) (n r : ℕ)
    (suffix : List (α × α)) :
    (∑ z : RawWorld α n, rawMass M n z *
      (if (actualMismatches M n z suffix).card = r then 1 else 0)) =
      ∑ A ∈ (Finset.range n).powersetCard r,
        p ^ (n - A.card) * (1 - p) ^ A.card := by
  sorry

theorem actual_exit_indicator {α : Type*} [Fintype α] (M : RawModel α)
    (r n : ℕ) (z : RawWorld α (n + 1)) (suffix : List (α × α)) :
    rawPrefixSurvives M r n z suffix - rawFullSurvives M r n z suffix =
      (if M.test n suffix z.1.1 z.1.2 then 0 else 1) *
        (if (actualMismatches M n z.2 (z.1 :: suffix)).card = r then 1 else 0) := by
  sorry

theorem actual_expected_exit {α : Type*} [Fintype α]
    (M : RawModel α) (p : ℝ) (hrows : RawRows M p) (r n : ℕ)
    (suffix : List (α × α)) :
    actualExpectedExit M r n suffix = prefixMass r n p := by
  sorry

theorem raw_offset_rows {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) :
    RawRows (rawOffsetModel P d fallback) (background α) := by
  sorry

theorem raw_paired_rows {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (p : ℝ) (hp : ∀ i, matchProbability (P i) = p) :
    RawRows (rawPairedModel P) p := by
  sorry

theorem actual_offset_mismatches {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) (hd : 0 < d)
    (n : ℕ) (z : RawWorld α n) (suffix : List (α × α)) (hlen : d ≤ suffix.length) :
    actualMismatches (rawOffsetModel P d fallback) n z suffix =
      mismatchSet (offsetMatches (rawForward n z ++ suffix) d fallback) n := by
  sorry

theorem actual_paired_mismatches {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (fallback : α) (n : ℕ) (z : RawWorld α n)
    (suffix : List (α × α)) :
    actualMismatches (rawPairedModel P) n z suffix =
      mismatchSet (pairedMatches (rawForward n z ++ suffix) fallback) n := by
  sorry

theorem offset_word_exit {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) (hd : 0 < d)
    (r n : ℕ) (suffix : List (α × α)) (hlen : d ≤ suffix.length) :
    offsetWordExit P d fallback r n suffix = prefixMass r n (background α) := by
  sorry

theorem paired_word_exit {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (p : ℝ) (hp : ∀ i, matchProbability (P i) = p)
    (fallback : α) (r n : ℕ) (suffix : List (α × α)) :
    pairedWordExit P fallback r n suffix = prefixMass r n p := by
  sorry

theorem averaged_actual_exit {α τ : Type*} [Fintype α] [Fintype τ]
    (M : RawModel α) (p : ℝ) (hrows : RawRows M p) (weight : τ → ℝ)
    (hweight : (∑ t : τ, weight t) = 1) (suffix : τ → List (α × α)) (r n : ℕ) :
    (∑ t : τ, weight t * actualExpectedExit M r n (suffix t)) = prefixMass r n p := by
  sorry

theorem actual_candidates_exit {α ι τ : Type*} [Fintype α] [Fintype τ]
    (U : Finset ι) (M : ι → RawModel α) (p : ι → ℝ)
    (hrows : ∀ i ∈ U, RawRows (M i) (p i)) (tailWeight : ι → τ → ℝ)
    (hweight : ∀ i ∈ U, (∑ t : τ, tailWeight i t) = 1)
    (suffix : ι → τ → List (α × α)) (r n : ℕ) (q : ℝ) :
    rawCandidateExit U M tailWeight suffix r n =
      expectedExit r n q 0 (U.image p) (fun x => ((U.filter (fun i => p i = x)).card : ℝ)) := by
  sorry

theorem actual_candidates_transform {α ι τ : Type*} [Fintype α] [Fintype τ]
    (U : Finset ι) (M : ι → RawModel α) (p : ι → ℝ)
    (hrows : ∀ i ∈ U, RawRows (M i) (p i)) (tailWeight : ℕ → ι → τ → ℝ)
    (hweight : ∀ k i, i ∈ U → (∑ t : τ, tailWeight k i t) = 1)
    (suffix : ℕ → ι → τ → List (α × α)) (r n : ℕ) (q : ℝ) :
    rawCandidateTransform U M tailWeight suffix r q n =
      moment (U.image p)
        (filteredWeight r q (fun x => ((U.filter (fun i => p i = x)).card : ℝ))) n := by
  sorry

theorem erased_word_eq_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (E : Finset (Fin k)) (x y : Fin k → α) :
    erasedWord E x = erasedWord E y ↔ wordMismatch x y ⊆ E := by
  sorry

theorem projection_multiplicity {α : Type*} [DecidableEq α] {k : ℕ}
    (x y : Fin k → α) (j : ℕ) :
    (∑ E ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      if erasedWord E x = erasedWord E y then 1 else 0) =
    if (wordMismatch x y).card ≤ j then
      (k - (wordMismatch x y).card).choose (j - (wordMismatch x y).card) else 0 := by
  sorry

theorem projection_statistics {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (j : ℕ) :
    projectionStatistic U x y j =
      ∑ d ∈ Finset.range (j + 1), (k - d).choose (j - d) * distanceHistogram U x y d := by
  sorry

theorem projection_last {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (j : ℕ) :
    projectionStatistic U x y j =
      (∑ d ∈ Finset.range j, (k - d).choose (j - d) * distanceHistogram U x y d) +
        distanceHistogram U x y j := by
  sorry

theorem triangular_profile_recovery {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (d : ℕ) :
    recoverProfile k (projectionStatistic U x y) d = distanceHistogram U x y d := by
  sorry

theorem survival_histogram_sum {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (r : ℕ) :
    finiteWordSurvival U x y r =
      ∑ d ∈ Finset.range (r + 1), distanceHistogram U x y d := by
  sorry

theorem counted_survival_correct {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (r : ℕ) :
    recoveredSurvival U x y r = finiteWordSurvival U x y r := by
  sorry

theorem bucket_dot_correct {ι κ β : Type*} [DecidableEq β]
    (U : Finset ι) (V : Finset κ) (f : ι → β) (g : κ → β) :
    bucketDot U V f g = ∑ i ∈ U, ∑ j ∈ V, if f i = g j then 1 else 0 := by
  sorry

theorem projection_buckets {α ι κ : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (V : Finset κ) (x : ι → Fin k → α) (y : κ → Fin k → α)
    (j : ℕ) :
    projectionStatistic (U ×ˢ V) (fun u => x u.1) (fun u => y u.2) j =
      ∑ E ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
        bucketDot U V (fun i => erasedWord E (x i)) (fun i => erasedWord E (y i)) := by
  sorry

theorem word_mismatch_coordinates {α : Type*} [DecidableEq α] {k : ℕ}
    (x y : Fin k → α) (baseMatches : ℕ → Bool)
    (hmatch : ∀ i : Fin k, baseMatches i.val = decide (x i = y i)) :
    (wordMismatch x y).map ⟨Fin.val, Fin.val_injective⟩ = mismatchSet baseMatches k := by
  sorry

theorem counted_survival_matches {α ι : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset ι) (x y : ι → Fin k → α) (baseMatches : ι → ℕ → Bool) (r : ℕ)
    (hmatch : ∀ u ∈ U, ∀ i : Fin k, baseMatches u i.val = decide (x u i = y u i)) :
    (recoveredSurvival U x y r : ℝ) = ∑ u ∈ U, wordSurvives r k (baseMatches u) := by
  sorry

theorem counted_expected_survival {α Ω ι : Type*} [DecidableEq α] {k : ℕ}
    (outcomes : Finset Ω) (U : Finset ι) (prob : Ω → ℝ)
    (x y : Ω → ι → Fin k → α) (baseMatches : Ω → ι → ℕ → Bool) (r : ℕ)
    (hmatch : ∀ ω ∈ outcomes, ∀ u ∈ U, ∀ i : Fin k,
      baseMatches ω u i.val = decide (x ω u i = y ω u i)) :
    (∑ ω ∈ outcomes, prob ω * (recoveredSurvival U (x ω) (y ω) r : ℝ)) =
      ∑ ω ∈ outcomes, prob ω * ∑ u ∈ U, wordSurvives r k (baseMatches ω u) := by
  sorry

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
  sorry

end MismatchSurvivalChallenge
