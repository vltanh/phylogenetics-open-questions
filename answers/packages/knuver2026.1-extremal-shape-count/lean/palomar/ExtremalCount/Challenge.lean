module

public import Mathlib

/-! Unordered rooted binary shapes here have children sorted by an injective natural code.
The count of optimal shapes is expressed as a finite rational sum over split profiles.
The last two claims concern exact polynomial behaviour on both sides of powers of two. -/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace ExtremalCount

inductive Shape where
  | leaf
  | fork (a b : Shape)
  deriving DecidableEq

def Shape.code : Shape → ℕ
  | .leaf => 0
  | .fork a b => Nat.pair a.code b.code + 1

def Shape.join (a b : Shape) : Shape :=
  if a.code ≤ b.code then .fork a b else .fork b a

def Shape.leaves : Shape → ℕ
  | .leaf => 1
  | .fork a b => a.leaves + b.leaves

def Shape.smallerSum : Shape → ℕ
  | .leaf => 0
  | .fork a b => a.smallerSum + b.smallerSum + min a.leaves b.leaves

def Shape.colless : Shape → ℕ
  | .leaf => 0
  | .fork a b =>
    a.colless + b.colless + (max a.leaves b.leaves - min a.leaves b.leaves)

def Shape.sackin : Shape → ℕ
  | .leaf => 0
  | .fork a b => a.sackin + b.sackin + a.leaves + b.leaves

def shapeTable : ℕ → List (Finset Shape)
  | 0 => [∅]
  | n + 1 =>
    let table := shapeTable n
    let s := n + 1
    let shapes := if s = 1 then {Shape.leaf} else
      (Finset.Icc 1 (s / 2)).biUnion fun b =>
        (((table[s - b]?).getD ∅).product ((table[b]?).getD ∅)).image
          fun pair => Shape.join pair.1 pair.2
    table ++ [shapes]

def shapes (n : ℕ) : Finset Shape := ((shapeTable n)[n]?).getD ∅

def bestScore (n : ℕ) : ℕ := (shapes n).sup Shape.smallerSum

def extremalCount (n : ℕ) : ℕ :=
  ((shapes n).filter fun tree => tree.smallerSum = bestScore n).card

def binaryPrefixSum (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Nat.log2 n + 1),
    let h : ℕ := 2 ^ j
    h * (n / (2 * h)) + (n % (2 * h) - h)

def splitSet (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (n / 2)).filter fun b =>
    binaryPrefixSum (n - b) + binaryPrefixSum b + b = binaryPrefixSum n).image
    fun b => (n - b, b)

def isPower (n : ℕ) : Bool := n != 0 && n == 2 ^ Nat.log2 n

def activeSizes (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun m => isPower m = false

inductive Rule where
  | unequal (large small : ℕ)
  | equalPair (size : ℕ)
  | equalFixed (size : ℕ)
  deriving DecidableEq

def Rule.parent : Rule → ℕ
  | .unequal a b => a + b
  | .equalPair b | .equalFixed b => 2 * b

def Rule.children (r : Rule) : List ℕ :=
  (match r with
  | .unequal a b => [a, b]
  | .equalPair b => [b, b]
  | .equalFixed b => [b]).filter fun s => !isPower s

def Rule.weight : Rule → ℚ
  | .unequal _ _ => 1
  | .equalPair _ | .equalFixed _ => 1 / 2

def rulesAt (s : ℕ) : Finset Rule :=
  (splitSet s).biUnion fun pair =>
    if pair.1 = pair.2 then {Rule.equalPair pair.1, Rule.equalFixed pair.1}
    else {Rule.unequal pair.1 pair.2}

def indexedRules (n : ℕ) : Finset Rule := (activeSizes n).biUnion rulesAt

abbrev Profile (n : ℕ) := (r : ↥(indexedRules n)) → Fin (n + 1)

def outgoing {n : ℕ} (profile : Profile n) (s : ℕ) : ℕ :=
  ∑ r : ↥(indexedRules n), if r.val.parent = s then (profile r).val else 0

def incoming {n : ℕ} (profile : Profile n) (s : ℕ) : ℕ :=
  ∑ r : ↥(indexedRules n), (profile r).val * (r.val.children.count s)

def ValidProfile {n : ℕ} (profile : Profile n) : Prop :=
  ∀ s ∈ activeSizes n,
    outgoing profile s = (if s = n then 1 else 0) + incoming profile s ∧
    outgoing profile s ≤ n / s

noncomputable def termWeight {n : ℕ} (profile : Profile n) : ℚ :=
  ((∏ s ∈ activeSizes n, ((outgoing profile s).factorial : ℚ)) /
    (∏ r : ↥(indexedRules n), ((profile r).val.factorial : ℚ))) *
    (∏ r : ↥(indexedRules n), r.val.weight ^ (profile r).val)

noncomputable def flowCount (n : ℕ) : ℚ := by
  classical
  exact ∑ profile : Profile n, if ValidProfile profile then termWeight profile else 0

def withZero (t : ℕ) : Finset (ℕ × ℕ) := insert (t, 0) (splitSet t)

def upperStart (t : ℕ) : ℕ := Nat.log2 t + 1

def lowerStart (t : ℕ) : ℕ := if t ≤ 1 then 1 else Nat.log2 (t - 1) + 2

end ExtremalCount

namespace ExtremalCountChallenge

open ExtremalCount

/-- On rooted binary shapes, the Colless–Sackin difference is minus twice the smaller-child sum. -/
theorem score_difference (tree : Shape) :
    (tree.colless : ℤ) - tree.sackin = -2 * tree.smallerSum := by
  sorry

/-- The source's optimal smaller-child sum is the binary prefix popcount. -/
theorem binary_digit_score_max (n : ℕ) (hn : 0 < n) :
    bestScore n = binaryPrefixSum n := by
  sorry

/-- Theorem 1, the explicit finite multinomial sum over size multiplicities. -/
theorem nonrecursive_count (n : ℕ) (hn : 0 < n) :
    (extremalCount n : ℚ) = if isPower n then 1 else flowCount n := by
  sorry

/-- Root partitions for a fixed offset just above a dyadic point. -/
theorem upper_root_splits (k t : ℕ) (hk : 1 ≤ k) (ht : 0 < t)
    (h : t < 2 ^ (k - 1)) :
    splitSet (2 ^ k + t) = insert (2 ^ k, t)
      ((withZero t).image fun p => (2 ^ (k - 1) + p.1, 2 ^ (k - 1) + p.2)) := by
  sorry

/-- Root partitions for a fixed offset just below a dyadic point. -/
theorem lower_root_splits (k t : ℕ) (hk : 2 ≤ k) (ht : 0 < t)
    (h : t ≤ 2 ^ (k - 2)) :
    splitSet (2 ^ k - t) =
      ((withZero t).image fun p => (2 ^ (k - 1) - p.2, 2 ^ (k - 1) - p.1)) := by
  sorry

/-- Theorem 2, exact polynomial degree on the upper ray. -/
theorem upper_dyadic_polynomial (t : ℕ) (ht : 0 < t) :
    ∃ q : Polynomial ℚ, q.natDegree = 2 * t - 1 ∧ 0 < q.leadingCoeff ∧
      ∀ k ≥ upperStart t, q.eval (k : ℚ) = (extremalCount (2 ^ k + t) : ℚ) := by
  sorry

/-- Theorem 2, exact polynomial degree on the lower ray. -/
theorem lower_dyadic_polynomial (t : ℕ) (ht : 0 < t) :
    ∃ q : Polynomial ℚ, q.natDegree = t - 1 ∧ 0 < q.leadingCoeff ∧
      ∀ k ≥ lowerStart t, q.eval (k : ℚ) = (extremalCount (2 ^ k - t) : ℚ) := by
  sorry

end ExtremalCountChallenge
