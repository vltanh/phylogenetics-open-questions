module
public import SackinOrbits.Results
public noncomputable section

namespace SackinOrbitsChallenge
open SackinOrbits

theorem code_iff_iso (a b : Tree) : a.code = b.code ↔ Iso a b :=
  SackinOrbits.code_iff_iso a b

theorem minimizers_as_marks (n : ℕ) (hn : 0 < n) :
    (minCodes n).ncard = orbitCount n.log2 (offset n) :=
  SackinOrbits.minimizers_as_marks n hn

theorem complement (h j : ℕ) (hj : j ≤ 2^h) :
    orbitCount h j = orbitCount h (2^h-j) :=
  SackinOrbits.complement h j hj

theorem marked_depth_formula (h j : ℕ) : orbitCount h j = closed h j :=
  SackinOrbits.marked_depth_formula h j

theorem sackin_count (n : ℕ) (hn : 0 < n) :
    (minCodes n).ncard = closed n.log2 (offset n) :=
  SackinOrbits.sackin_count n hn

theorem top_positive (j : ℕ) (hj : 0 < j) : 0 < coefficient j (j-1) :=
  SackinOrbits.top_positive j hj

theorem product_row (h j : ℕ) :
    2 * orbitCount (h+1) j =
      (∑ i ∈ Finset.range (j+1), orbitCount h i * orbitCount h (j-i)) +
      (if 2 ∣ j then orbitCount h (j/2) else 0) :=
  SackinOrbits.product_row h j

theorem newton_difference (j r : ℕ) (hj : 0 < j) (hr : r < j) :
    (coefficient j r : ℤ) = ∑ i ∈ Finset.range (r+1),
      (-1 : ℤ)^(r-i) * (Nat.choose r i : ℤ) * (orbitCount i j : ℤ) :=
  SackinOrbits.newton_difference j r hj hr

theorem first_columns (h : ℕ) :
    orbitCount h 2 = h ∧ orbitCount h 3 = Nat.choose h 2 ∧
    orbitCount h 4 = Nat.choose h 2 + 2 * Nat.choose h 3 ∧
    orbitCount h 5 = 3 * Nat.choose h 3 + 5 * Nat.choose h 4 :=
  SackinOrbits.first_columns h

theorem row_sums (h : ℕ) : rowSum 0 = 1 ∧
    2 * rowSum (h+1) = rowSum h * (rowSum h + 3) :=
  SackinOrbits.row_sums h

end SackinOrbitsChallenge
