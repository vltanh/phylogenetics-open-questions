import Mathlib

/-!
Definitions for the literature-resolution audit of misof2009.5.
All score aggregation is deterministic. No stochastic or biological interpretation is built in.
-/

namespace CrossBlockChallenge
open scoped BigOperators

/-- Each cross-block comparison is included once, oriented from A to B. -/
def crossPairs {α : Type*} [DecidableEq α] (A B : Finset α) : Finset (α × α) :=
  A.product B

def crossMean {α : Type*} [DecidableEq α] (A B : Finset α) (s : α → α → ℚ) : ℚ :=
  (∑ p ∈ crossPairs A B, s p.1 p.2) / ((A.card : ℚ) * (B.card : ℚ))

/-- The sorted sign list has `negative` entries -1 followed by positive entries +1. -/
def binaryEntry (negative index : ℕ) : ℚ := if index < negative then -1 else 1

/-- Standard median: average the two middle entries, also when they coincide.
Only nonempty sign lists are used in the theorems. -/
def binaryMedian (positive negative : ℕ) : ℚ :=
  (binaryEntry negative ((positive + negative - 1) / 2) +
    binaryEntry negative ((positive + negative) / 2)) / 2

def withinCount (a b : ℕ) : ℕ := a.choose 2 + b.choose 2

def crossCount (a b : ℕ) : ℕ := a * b

/-- All within-block scores are +1 and all cross-block scores are -1. -/
def globalBinaryMean (a b : ℕ) : ℚ :=
  ((withinCount a b : ℚ) - (crossCount a b : ℚ)) /
    ((withinCount a b : ℚ) + (crossCount a b : ℚ))

abbrev Matrix (a b : ℕ) := Fin a → Fin b → ℚ

def matrixSum {a b : ℕ} (s : Matrix a b) : ℚ := ∑ i, ∑ j, s i j

def rowSum {a b : ℕ} (s : Matrix a b) (i : Fin a) : ℚ := ∑ j, s i j

def colSum {a b : ℕ} (s : Matrix a b) (j : Fin b) : ℚ := ∑ i, s i j

def classMean {a b : ℕ} (s : Matrix a b) : ℚ := matrixSum s / ((a : ℚ) * (b : ℚ))

/-- The mean after adding one extra copy of class i. -/
def rowDuplicateMean {a b : ℕ} (s : Matrix a b) (i : Fin a) : ℚ :=
  (matrixSum s + rowSum s i) / (((a : ℚ) + 1) * (b : ℚ))

/-- The mean after adding one extra copy of class j. -/
def colDuplicateMean {a b : ℕ} (s : Matrix a b) (j : Fin b) : ℚ :=
  (matrixSum s + colSum s j) / ((a : ℚ) * ((b : ℚ) + 1))

/-- Duplicating both classes adds their intersection one additional time. -/
def bothDuplicateMean {a b : ℕ} (s : Matrix a b) (i : Fin a) (j : Fin b) : ℚ :=
  (matrixSum s + rowSum s i + colSum s j + s i j) /
    (((a : ℚ) + 1) * ((b : ℚ) + 1))

def DuplicationStable {a b : ℕ} (s : Matrix a b) : Prop :=
  (∀ i, rowDuplicateMean s i = classMean s) ∧
  (∀ j, colDuplicateMean s j = classMean s) ∧
  (∀ i j, bothDuplicateMean s i j = classMean s)

def rawCloneMean {a b : ℕ} (s : Matrix a b) (m : Fin a → ℕ) (n : Fin b → ℕ) : ℚ :=
  (∑ i, ∑ j, (m i : ℚ) * (n j : ℚ) * s i j) /
    ((∑ i, (m i : ℚ)) * (∑ j, (n j : ℚ)))

def AllCloneInvariant {a b : ℕ} (s : Matrix a b) : Prop :=
  ∀ (m : Fin a → ℕ) (n : Fin b → ℕ),
    (∀ i, 0 < m i) → (∀ j, 0 < n j) → rawCloneMean s m n = classMean s

def doubleCount {a : ℕ} (i k : Fin a) : ℕ := if k = i then 2 else 1

def doubleWeight {a : ℕ} (i k : Fin a) : ℚ := 1 + if k = i then 1 else 0

/-- Sum over literal copies, each pair given inverse multiplicity weight. -/
def inverseCloneSum {a b : ℕ} (s : Matrix a b) (m : Fin a → ℕ) (n : Fin b → ℕ) : ℚ :=
  ∑ i, ∑ j, ∑ _u : Fin (m i), ∑ _v : Fin (n j), s i j / ((m i : ℚ) * (n j : ℚ))

def inverseCloneMean {a b : ℕ} (s : Matrix a b) (m : Fin a → ℕ) (n : Fin b → ℕ) : ℚ :=
  inverseCloneSum s m n / ((a : ℚ) * (b : ℚ))


-- BEGIN TARGET mem_crossPairs
/-- Paper Proposition 1(a). -/
theorem mem_crossPairs {α : Type*} [DecidableEq α] (A B : Finset α) (x y : α) :
    (x, y) ∈ crossPairs A B ↔ x ∈ A ∧ y ∈ B := by
  sorry
-- END TARGET

-- BEGIN TARGET card_crossPairs
/-- Paper Proposition 1(a). -/
theorem card_crossPairs {α : Type*} [DecidableEq α] (A B : Finset α) :
    (crossPairs A B).card = A.card * B.card := by
  sorry
-- END TARGET

-- BEGIN TARGET cross_has_no_within
/-- Paper Proposition 1(b). -/
theorem cross_has_no_within {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : Disjoint A B) (x y : α) (hxy : (x, y) ∈ crossPairs A B) :
    x ≠ y ∧ ¬(x ∈ A ∧ y ∈ A) ∧ ¬(x ∈ B ∧ y ∈ B) := by
  sorry
-- END TARGET

-- BEGIN TARGET crossMean_congr
/-- Paper Proposition 1(c): unselected comparisons cannot affect this mean. -/
theorem crossMean_congr {α : Type*} [DecidableEq α] (A B : Finset α)
    (s t : α → α → ℚ) (hst : ∀ x ∈ A, ∀ y ∈ B, s x y = t x y) :
    crossMean A B s = crossMean A B t := by
  sorry
-- END TARGET

-- BEGIN TARGET crossMean_constant
/-- Paper Proposition 1(d). -/
theorem crossMean_constant {α : Type*} [DecidableEq α] (A B : Finset α)
    (hA : A.Nonempty) (hB : B.Nonempty) (c : ℚ) :
    crossMean A B (fun _ _ => c) = c := by
  sorry
-- END TARGET

-- BEGIN TARGET binaryMedian_formula
/-- Paper Lemma 2: the actual middle-index formula for a nonempty binary score list. -/
theorem binaryMedian_formula (p n : ℕ) (h : 0 < p + n) :
    binaryMedian p n = if p < n then -1 else if n < p then 1 else 0 := by
  sorry
-- END TARGET

-- BEGIN TARGET binaryMedian_negative_iff
/-- Paper Lemma 2. -/
theorem binaryMedian_negative_iff (p n : ℕ) (h : 0 < p + n) :
    binaryMedian p n < 0 ↔ p < n := by
  sorry
-- END TARGET

-- BEGIN TARGET imbalance_identity
/-- Paper Theorem 3(a). -/
theorem imbalance_identity (a b : ℕ) :
    2 * ((withinCount a b : ℚ) - (crossCount a b : ℚ)) =
      ((a : ℚ) - (b : ℚ)) ^ 2 - ((a : ℚ) + (b : ℚ)) := by
  sorry
-- END TARGET

-- BEGIN TARGET global_mean_negative_iff
/-- Paper Theorem 3(b), mean version. -/
theorem global_mean_negative_iff (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    globalBinaryMean a b < 0 ↔ ((a : ℚ) - (b : ℚ)) ^ 2 < (a : ℚ) + (b : ℚ) := by
  sorry
-- END TARGET

-- BEGIN TARGET global_median_negative_iff
/-- Paper Theorem 3(b), median version. -/
theorem global_median_negative_iff (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    binaryMedian (withinCount a b) (crossCount a b) < 0 ↔
      ((a : ℚ) - (b : ℚ)) ^ 2 < (a : ℚ) + (b : ℚ) := by
  sorry
-- END TARGET

-- BEGIN TARGET one_vs_many_not_flagged
/-- Paper Corollary 4: an unrestricted family of missed negative cross profiles. -/
theorem one_vs_many_not_flagged (b : ℕ) (hb : 3 ≤ b) :
    0 ≤ globalBinaryMean 1 b ∧ 0 ≤ binaryMedian (withinCount 1 b) (crossCount 1 b) := by
  sorry
-- END TARGET

-- BEGIN TARGET imbalance_example
/-- Paper Corollary 4: the first strict one-versus-many example. -/
theorem imbalance_example :
    globalBinaryMean 1 4 = 1 / 5 ∧
    binaryMedian (withinCount 1 4) (crossCount 1 4) = 1 := by
  sorry
-- END TARGET

-- BEGIN TARGET replication_cell_forced
/-- Paper Lemma 5: inclusion-exclusion of four duplicate totals. -/
theorem replication_cell_forced (a b T R C x q : ℚ)
    (h0 : T = q * (a * b))
    (h1 : T + R = q * ((a + 1) * b))
    (h2 : T + C = q * (a * (b + 1)))
    (h3 : T + R + C + x = q * ((a + 1) * (b + 1))) : x = q := by
  sorry
-- END TARGET

-- BEGIN TARGET constant_matrix_sums
/-- Paper Lemma 6. -/
theorem constant_matrix_sums (a b : ℕ) (q : ℚ) :
    matrixSum (fun (_i : Fin a) (_j : Fin b) => q) = (a : ℚ) * (b : ℚ) * q ∧
    (∀ i : Fin a, rowSum (fun _ (_j : Fin b) => q) i = (b : ℚ) * q) ∧
    (∀ j : Fin b, colSum (fun (_i : Fin a) _ => q) j = (a : ℚ) * q) := by
  sorry
-- END TARGET

-- BEGIN TARGET constant_class_mean
/-- Paper Lemma 6. -/
theorem constant_class_mean (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (q : ℚ) :
    classMean (fun (_i : Fin a) (_j : Fin b) => q) = q := by
  sorry
-- END TARGET

-- BEGIN TARGET duplication_stable_iff_constant
/-- Paper Theorem 7(a): checking one row, one column and their joint duplication suffices. -/
theorem duplication_stable_iff_constant (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (s : Matrix a b) : DuplicationStable s ↔ ∃ q : ℚ, ∀ i j, s i j = q := by
  sorry
-- END TARGET

-- BEGIN TARGET double_count_positive
/-- Paper Lemma 8: legal integer multiplicities for the duplicate tests. -/
theorem double_count_positive (a : ℕ) (i k : Fin a) : 0 < doubleCount i k := by
  sorry
-- END TARGET

-- BEGIN TARGET cast_double_count
/-- Paper Lemma 8. -/
theorem cast_double_count (a : ℕ) (i k : Fin a) :
    (doubleCount i k : ℚ) = doubleWeight i k := by
  sorry
-- END TARGET

-- BEGIN TARGET double_weight_sum
/-- Paper Lemma 8. -/
theorem double_weight_sum (a : ℕ) (i : Fin a) :
    (∑ k, doubleWeight i k) = (a : ℚ) + 1 := by
  sorry
-- END TARGET

-- BEGIN TARGET duplicate_sum_formulas
/-- Paper Lemma 8: the formulas count actual integer-multiplicity pair sums. -/
theorem duplicate_sum_formulas (a b : ℕ) (s : Matrix a b) (i : Fin a) (j : Fin b) :
    (∑ k, ∑ l, doubleWeight i k * s k l) = matrixSum s + rowSum s i ∧
    (∑ k, ∑ l, doubleWeight j l * s k l) = matrixSum s + colSum s j ∧
    (∑ k, ∑ l, doubleWeight i k * doubleWeight j l * s k l) =
      matrixSum s + rowSum s i + colSum s j + s i j := by
  sorry
-- END TARGET

-- BEGIN TARGET clone_test_means
/-- Paper Lemma 8. -/
theorem clone_test_means (a b : ℕ) (s : Matrix a b) (i : Fin a) (j : Fin b) :
    rawCloneMean s (doubleCount i) (fun _ => 1) = rowDuplicateMean s i ∧
    rawCloneMean s (fun _ => 1) (doubleCount j) = colDuplicateMean s j ∧
    rawCloneMean s (doubleCount i) (doubleCount j) = bothDuplicateMean s i j := by
  sorry
-- END TARGET

-- BEGIN TARGET constant_raw_clone_mean
/-- Paper Lemma 9. -/
theorem constant_raw_clone_mean (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (q : ℚ) (m : Fin a → ℕ) (n : Fin b → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j) :
    rawCloneMean (fun (_i : Fin a) (_j : Fin b) => q) m n = q := by
  sorry
-- END TARGET

-- BEGIN TARGET all_clone_invariant_iff_constant
/-- Paper Theorem 7(b): arbitrary independent cloning, not just whole-block copying. -/
theorem all_clone_invariant_iff_constant (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (s : Matrix a b) : AllCloneInvariant s ↔ ∃ q : ℚ, ∀ i j, s i j = q := by
  sorry
-- END TARGET

-- BEGIN TARGET inverse_clone_sum_eq
/-- Paper Theorem 10(a): every literal copy pair is counted, with reciprocal weight. -/
theorem inverse_clone_sum_eq (a b : ℕ) (s : Matrix a b)
    (m : Fin a → ℕ) (n : Fin b → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j) :
    inverseCloneSum s m n = matrixSum s := by
  sorry
-- END TARGET

-- BEGIN TARGET inverse_clone_mean_eq
/-- Paper Theorem 10(b): arbitrary class multiplicities disappear exactly. -/
theorem inverse_clone_mean_eq (a b : ℕ) (s : Matrix a b)
    (m : Fin a → ℕ) (n : Fin b → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j) :
    inverseCloneMean s m n = classMean s := by
  sorry
-- END TARGET

end CrossBlockChallenge
