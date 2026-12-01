module
public import SackinOrbits.Defs
public noncomputable section

namespace SackinOrbits

theorem code_iff_iso (a b : Tree) : a.code = b.code ↔ Iso a b := by
  sorry

theorem minimizers_as_marks (n : ℕ) (hn : 0 < n) :
    (minCodes n).ncard = orbitCount n.log2 (offset n) := by
  sorry

theorem complement (h j : ℕ) (hj : j ≤ 2^h) :
    orbitCount h j = orbitCount h (2^h-j) := by
  sorry

theorem marked_depth_formula (h j : ℕ) : orbitCount h j = closed h j := by
  sorry

theorem sackin_count (n : ℕ) (hn : 0 < n) :
    (minCodes n).ncard = closed n.log2 (offset n) := by
  rw [minimizers_as_marks n hn, marked_depth_formula]

theorem top_positive (j : ℕ) (hj : 0 < j) : 0 < coefficient j (j-1) := by
  sorry

theorem product_row (h j : ℕ) :
    2 * orbitCount (h+1) j =
      (∑ i ∈ Finset.range (j+1), orbitCount h i * orbitCount h (j-i)) +
      (if 2 ∣ j then orbitCount h (j/2) else 0) := by
  sorry

theorem newton_difference (j r : ℕ) (hj : 0 < j) (hr : r < j) :
    (coefficient j r : ℤ) = ∑ i ∈ Finset.range (r+1),
      (-1 : ℤ)^(r-i) * (Nat.choose r i : ℤ) * (orbitCount i j : ℤ) := by
  sorry

theorem first_columns (h : ℕ) :
    orbitCount h 2 = h ∧ orbitCount h 3 = Nat.choose h 2 ∧
    orbitCount h 4 = Nat.choose h 2 + 2 * Nat.choose h 3 ∧
    orbitCount h 5 = 3 * Nat.choose h 3 + 5 * Nat.choose h 4 := by
  sorry

theorem row_sums (h : ℕ) : rowSum 0 = 1 ∧
    2 * rowSum (h+1) = rowSum h * (rowSum h + 3) := by
  sorry

end SackinOrbits
