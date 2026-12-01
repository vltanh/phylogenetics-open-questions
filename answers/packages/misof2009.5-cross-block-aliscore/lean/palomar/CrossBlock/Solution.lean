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
  simp [crossPairs]
-- END TARGET

-- BEGIN TARGET card_crossPairs
/-- Paper Proposition 1(a). -/
theorem card_crossPairs {α : Type*} [DecidableEq α] (A B : Finset α) :
    (crossPairs A B).card = A.card * B.card := by
  simp [crossPairs]
-- END TARGET

-- BEGIN TARGET cross_has_no_within
/-- Paper Proposition 1(b). -/
theorem cross_has_no_within {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : Disjoint A B) (x y : α) (hxy : (x, y) ∈ crossPairs A B) :
    x ≠ y ∧ ¬(x ∈ A ∧ y ∈ A) ∧ ¬(x ∈ B ∧ y ∈ B) := by
  obtain ⟨hx, hy⟩ := (mem_crossPairs A B x y).1 hxy
  have hd := Finset.disjoint_left.1 h
  refine ⟨?_, ?_, ?_⟩
  · intro he
    subst y
    exact hd hx hy
  · intro hh
    exact hd hh.2 hy
  · intro hh
    exact hd hx hh.1
-- END TARGET

-- BEGIN TARGET crossMean_congr
/-- Paper Proposition 1(c): unselected comparisons cannot affect this mean. -/
theorem crossMean_congr {α : Type*} [DecidableEq α] (A B : Finset α)
    (s t : α → α → ℚ) (hst : ∀ x ∈ A, ∀ y ∈ B, s x y = t x y) :
    crossMean A B s = crossMean A B t := by
  unfold crossMean
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hx, hy⟩ := (mem_crossPairs A B p.1 p.2).1 hp
  exact hst p.1 hx p.2 hy
-- END TARGET

-- BEGIN TARGET crossMean_constant
/-- Paper Proposition 1(d). -/
theorem crossMean_constant {α : Type*} [DecidableEq α] (A B : Finset α)
    (hA : A.Nonempty) (hB : B.Nonempty) (c : ℚ) :
    crossMean A B (fun _ _ => c) = c := by
  have hAc : (A.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hA)
  have hBc : (B.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hB)
  simp only [crossMean, Finset.sum_const, card_crossPairs, nsmul_eq_mul, Nat.cast_mul]
  field_simp [hAc, hBc] <;> ring
-- END TARGET

-- BEGIN TARGET binaryMedian_formula
/-- Paper Lemma 2: the actual middle-index formula for a nonempty binary score list. -/
theorem binaryMedian_formula (p n : ℕ) (h : 0 < p + n) :
    binaryMedian p n = if p < n then -1 else if n < p then 1 else 0 := by
  unfold binaryMedian
  by_cases hpn : p < n
  · have hlo : (p + n - 1) / 2 < n := by omega
    have hhi : (p + n) / 2 < n := by omega
    norm_num [binaryEntry, hpn, hlo, hhi]
  · by_cases hnp : n < p
    · have hlo : ¬(p + n - 1) / 2 < n := by omega
      have hhi : ¬(p + n) / 2 < n := by omega
      norm_num [binaryEntry, hpn, hnp, hlo, hhi]
    · have hlo : (p + n - 1) / 2 < n := by omega
      have hhi : ¬(p + n) / 2 < n := by omega
      norm_num [binaryEntry, hpn, hnp, hlo, hhi]
-- END TARGET

-- BEGIN TARGET binaryMedian_negative_iff
/-- Paper Lemma 2. -/
theorem binaryMedian_negative_iff (p n : ℕ) (h : 0 < p + n) :
    binaryMedian p n < 0 ↔ p < n := by
  rw [binaryMedian_formula p n h]
  split_ifs <;> norm_num <;> omega
-- END TARGET

-- BEGIN TARGET imbalance_identity
/-- Paper Theorem 3(a). -/
theorem imbalance_identity (a b : ℕ) :
    2 * ((withinCount a b : ℚ) - (crossCount a b : ℚ)) =
      ((a : ℚ) - (b : ℚ)) ^ 2 - ((a : ℚ) + (b : ℚ)) := by
  simp only [withinCount, crossCount, Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two]
  ring
-- END TARGET

-- BEGIN TARGET global_mean_negative_iff
/-- Paper Theorem 3(b), mean version. -/
theorem global_mean_negative_iff (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    globalBinaryMean a b < 0 ↔ ((a : ℚ) - (b : ℚ)) ^ 2 < (a : ℚ) + (b : ℚ) := by
  have hcross : 0 < (crossCount a b : ℚ) := by
    exact_mod_cast (Nat.mul_pos ha hb)
  have hden : 0 < (withinCount a b : ℚ) + (crossCount a b : ℚ) :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hcross
  have hi := imbalance_identity a b
  unfold globalBinaryMean
  constructor
  · intro h
    have hh := (div_lt_iff₀ hden).1 h
    nlinarith
  · intro h
    apply (div_lt_iff₀ hden).2
    nlinarith
-- END TARGET

-- BEGIN TARGET global_median_negative_iff
/-- Paper Theorem 3(b), median version. -/
theorem global_median_negative_iff (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    binaryMedian (withinCount a b) (crossCount a b) < 0 ↔
      ((a : ℚ) - (b : ℚ)) ^ 2 < (a : ℚ) + (b : ℚ) := by
  have hcross : 0 < crossCount a b := Nat.mul_pos ha hb
  rw [binaryMedian_negative_iff _ _ (by omega)]
  have hi := imbalance_identity a b
  constructor
  · intro h
    have hq : (withinCount a b : ℚ) < (crossCount a b : ℚ) := by exact_mod_cast h
    nlinarith
  · intro h
    have hq : (withinCount a b : ℚ) < (crossCount a b : ℚ) := by nlinarith
    exact_mod_cast hq
-- END TARGET

-- BEGIN TARGET one_vs_many_not_flagged
/-- Paper Corollary 4: an unrestricted family of missed negative cross profiles. -/
theorem one_vs_many_not_flagged (b : ℕ) (hb : 3 ≤ b) :
    0 ≤ globalBinaryMean 1 b ∧ 0 ≤ binaryMedian (withinCount 1 b) (crossCount 1 b) := by
  have hbpos : 0 < b := by omega
  have hbq : (3 : ℚ) ≤ b := by exact_mod_cast hb
  have hbound : ¬(((1 : ℚ) - (b : ℚ)) ^ 2 < (1 : ℚ) + (b : ℚ)) := by
    nlinarith [sq_nonneg ((b : ℚ) - 3)]
  constructor
  · exact le_of_not_gt (fun hn => hbound ((global_mean_negative_iff 1 b (by omega) hbpos).1 hn))
  · exact le_of_not_gt (fun hn => hbound ((global_median_negative_iff 1 b (by omega) hbpos).1 hn))
-- END TARGET

-- BEGIN TARGET imbalance_example
/-- Paper Corollary 4: the first strict one-versus-many example. -/
theorem imbalance_example :
    globalBinaryMean 1 4 = 1 / 5 ∧
    binaryMedian (withinCount 1 4) (crossCount 1 4) = 1 := by
  have hchoose : Nat.choose 4 2 = 6 := by decide
  norm_num [globalBinaryMean, withinCount, crossCount, binaryMedian, binaryEntry, hchoose]
-- END TARGET

-- BEGIN TARGET replication_cell_forced
/-- Paper Lemma 5: inclusion-exclusion of four duplicate totals. -/
theorem replication_cell_forced (a b T R C x q : ℚ)
    (h0 : T = q * (a * b))
    (h1 : T + R = q * ((a + 1) * b))
    (h2 : T + C = q * (a * (b + 1)))
    (h3 : T + R + C + x = q * ((a + 1) * (b + 1))) : x = q := by
  linear_combination h3 - h1 - h2 + h0
-- END TARGET

-- BEGIN TARGET constant_matrix_sums
/-- Paper Lemma 6. -/
theorem constant_matrix_sums (a b : ℕ) (q : ℚ) :
    matrixSum (fun (_i : Fin a) (_j : Fin b) => q) = (a : ℚ) * (b : ℚ) * q ∧
    (∀ i : Fin a, rowSum (fun _ (_j : Fin b) => q) i = (b : ℚ) * q) ∧
    (∀ j : Fin b, colSum (fun (_i : Fin a) _ => q) j = (a : ℚ) * q) := by
  simp [matrixSum, rowSum, colSum, mul_assoc]
-- END TARGET

-- BEGIN TARGET constant_class_mean
/-- Paper Lemma 6. -/
theorem constant_class_mean (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (q : ℚ) :
    classMean (fun (_i : Fin a) (_j : Fin b) => q) = q := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  rw [classMean, (constant_matrix_sums a b q).1]
  exact (div_eq_iff (mul_ne_zero ha0 hb0)).2 (by ring)
-- END TARGET

-- BEGIN TARGET duplication_stable_iff_constant
/-- Paper Theorem 7(a): checking one row, one column and their joint duplication suffices. -/
theorem duplication_stable_iff_constant (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (s : Matrix a b) : DuplicationStable s ↔ ∃ q : ℚ, ∀ i j, s i j = q := by
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hab : (a : ℚ) * (b : ℚ) ≠ 0 := (mul_pos haq hbq).ne'
  have hab1 : ((a : ℚ) + 1) * (b : ℚ) ≠ 0 := (mul_pos (by linarith) hbq).ne'
  have hab2 : (a : ℚ) * ((b : ℚ) + 1) ≠ 0 := (mul_pos haq (by linarith)).ne'
  have hab3 : ((a : ℚ) + 1) * ((b : ℚ) + 1) ≠ 0 :=
    (mul_pos (by linarith) (by linarith)).ne'
  constructor
  · rintro ⟨hr, hc, hrc⟩
    refine ⟨classMean s, ?_⟩
    intro i j
    have h0 : matrixSum s = classMean s * ((a : ℚ) * (b : ℚ)) :=
      (div_eq_iff hab).1 rfl
    have h1 := (div_eq_iff hab1).1 (hr i)
    have h2 := (div_eq_iff hab2).1 (hc j)
    have h3 := (div_eq_iff hab3).1 (hrc i j)
    exact replication_cell_forced a b (matrixSum s) (rowSum s i) (colSum s j)
      (s i j) (classMean s) h0 h1 h2 h3
  · rintro ⟨q, hq⟩
    have hs : s = fun _ _ => q := by funext i j; exact hq i j
    subst s
    have hsum := constant_matrix_sums a b q
    have hmean := constant_class_mean a b ha hb q
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [rowDuplicateMean, hsum.1, hsum.2.1 i, hmean]
      exact (div_eq_iff hab1).2 (by ring)
    · intro j
      rw [colDuplicateMean, hsum.1, hsum.2.2 j, hmean]
      exact (div_eq_iff hab2).2 (by ring)
    · intro i j
      rw [bothDuplicateMean, hsum.1, hsum.2.1 i, hsum.2.2 j, hmean]
      exact (div_eq_iff hab3).2 (by ring)
-- END TARGET

-- BEGIN TARGET double_count_positive
/-- Paper Lemma 8: legal integer multiplicities for the duplicate tests. -/
theorem double_count_positive (a : ℕ) (i k : Fin a) : 0 < doubleCount i k := by
  unfold doubleCount
  split_ifs <;> omega
-- END TARGET

-- BEGIN TARGET cast_double_count
/-- Paper Lemma 8. -/
theorem cast_double_count (a : ℕ) (i k : Fin a) :
    (doubleCount i k : ℚ) = doubleWeight i k := by
  by_cases h : k = i <;> norm_num [doubleCount, doubleWeight, h]
-- END TARGET

-- BEGIN TARGET double_weight_sum
/-- Paper Lemma 8. -/
theorem double_weight_sum (a : ℕ) (i : Fin a) :
    (∑ k, doubleWeight i k) = (a : ℚ) + 1 := by
  simp [doubleWeight, Finset.sum_add_distrib]
-- END TARGET

-- BEGIN TARGET duplicate_sum_formulas
/-- Paper Lemma 8: the formulas count actual integer-multiplicity pair sums. -/
theorem duplicate_sum_formulas (a b : ℕ) (s : Matrix a b) (i : Fin a) (j : Fin b) :
    (∑ k, ∑ l, doubleWeight i k * s k l) = matrixSum s + rowSum s i ∧
    (∑ k, ∑ l, doubleWeight j l * s k l) = matrixSum s + colSum s j ∧
    (∑ k, ∑ l, doubleWeight i k * doubleWeight j l * s k l) =
      matrixSum s + rowSum s i + colSum s j + s i j := by
  simp [doubleWeight, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite,
    matrixSum, rowSum, colSum] <;> ring
-- END TARGET

-- BEGIN TARGET clone_test_means
/-- Paper Lemma 8. -/
theorem clone_test_means (a b : ℕ) (s : Matrix a b) (i : Fin a) (j : Fin b) :
    rawCloneMean s (doubleCount i) (fun _ => 1) = rowDuplicateMean s i ∧
    rawCloneMean s (fun _ => 1) (doubleCount j) = colDuplicateMean s j ∧
    rawCloneMean s (doubleCount i) (doubleCount j) = bothDuplicateMean s i j := by
  have hf := duplicate_sum_formulas a b s i j
  unfold rawCloneMean rowDuplicateMean colDuplicateMean bothDuplicateMean
  simp only [cast_double_count, Nat.cast_one, mul_one, one_mul]
  rw [hf.1, hf.2.1, hf.2.2]
  simp [double_weight_sum]
-- END TARGET

-- BEGIN TARGET constant_raw_clone_mean
/-- Paper Lemma 9. -/
theorem constant_raw_clone_mean (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (q : ℚ) (m : Fin a → ℕ) (n : Fin b → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j) :
    rawCloneMean (fun (_i : Fin a) (_j : Fin b) => q) m n = q := by
  have hmpos : 0 < ∑ i : Fin a, (m i : ℚ) := by
    apply Finset.sum_pos
    · intro i _
      exact_mod_cast hm i
    · exact ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have hnpos : 0 < ∑ j : Fin b, (n j : ℚ) := by
    apply Finset.sum_pos
    · intro j _
      exact_mod_cast hn j
    · exact ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  unfold rawCloneMean
  apply (div_eq_iff (mul_pos hmpos hnpos).ne').2
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring
-- END TARGET

-- BEGIN TARGET all_clone_invariant_iff_constant
/-- Paper Theorem 7(b): arbitrary independent cloning, not just whole-block copying. -/
theorem all_clone_invariant_iff_constant (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (s : Matrix a b) : AllCloneInvariant s ↔ ∃ q : ℚ, ∀ i j, s i j = q := by
  constructor
  · intro h
    apply (duplication_stable_iff_constant a b ha hb s).1
    let i0 : Fin a := ⟨0, ha⟩
    let j0 : Fin b := ⟨0, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [← (clone_test_means a b s i j0).1]
      exact h (doubleCount i) (fun _ => 1) (double_count_positive a i) (by intro; omega)
    · intro j
      rw [← (clone_test_means a b s i0 j).2.1]
      exact h (fun _ => 1) (doubleCount j) (by intro; omega) (double_count_positive b j)
    · intro i j
      rw [← (clone_test_means a b s i j).2.2]
      exact h (doubleCount i) (doubleCount j) (double_count_positive a i) (double_count_positive b j)
  · rintro ⟨q, hq⟩
    have hs : s = fun _ _ => q := by funext i j; exact hq i j
    subst s
    intro m n hm hn
    rw [constant_raw_clone_mean a b ha hb q m n hm hn, constant_class_mean a b ha hb q]
-- END TARGET

-- BEGIN TARGET inverse_clone_sum_eq
/-- Paper Theorem 10(a): every literal copy pair is counted, with reciprocal weight. -/
theorem inverse_clone_sum_eq (a b : ℕ) (s : Matrix a b)
    (m : Fin a → ℕ) (n : Fin b → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j) :
    inverseCloneSum s m n = matrixSum s := by
  unfold inverseCloneSum matrixSum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hm0 : (m i : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hm i))
  have hn0 : (n j : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hn j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm0, hn0] <;> ring
-- END TARGET

-- BEGIN TARGET inverse_clone_mean_eq
/-- Paper Theorem 10(b): arbitrary class multiplicities disappear exactly. -/
theorem inverse_clone_mean_eq (a b : ℕ) (s : Matrix a b)
    (m : Fin a → ℕ) (n : Fin b → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j) :
    inverseCloneMean s m n = classMean s := by
  unfold inverseCloneMean classMean
  rw [inverse_clone_sum_eq a b s m n hm hn]
-- END TARGET

end CrossBlockChallenge
