module

public import Mathlib

/-! Definitions for the finite mismatch-survival experiment.  The sequence bridge is a
backwards finite product-measure sum: a new independent site-pair can be compared to a
coordinate in the already exposed suffix.  This permits overlapping off-diagonal words. -/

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
