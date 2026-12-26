import HomologyInstability.Main

namespace HomologyInstabilityChallenge

open HomologyInstability
open Finset
open scoped BigOperators

theorem count_difference_bound {ι : Type*} [Fintype ι] (x y : ι → Cell)
    (hlen : present x = present y) {d : ℕ}
    (hd : countC y = countC x + d) :
    d + leftGap x y ≤ pairCost x y := by
  exact HomologyInstability.count_difference_bound x y hlen hd

theorem alignment_pair_lower_bound {k n q : ℕ} (A : Alignment k n q)
    (i j : Fin k) (hij : i ≤ j) :
    q * (j.val - i.val) + leftGap (A.cell i) (A.cell j) ≤
      pairCost (A.cell i) (A.cell j) := by
  exact HomologyInstability.alignment_pair_lower_bound A i j hij

theorem sp_lower_bound {k n q : ℕ} (A : Alignment k n q) :
    optimumCost k q ≤ spCost A := by
  exact HomologyInstability.sp_lower_bound A

theorem optimum_no_gaps {k n q : ℕ} (A : Alignment k n q)
    (hopt : spCost A = optimumCost k q) :
    ∀ i c, A.cell i c ≠ none := by
  exact HomologyInstability.optimum_no_gaps A hopt

theorem optimum_diagonal {k n q : ℕ} (hk : 0 < k) (A : Alignment k n q)
    (hopt : spCost A = optimumCost k q) : Diagonal A := by
  exact HomologyInstability.optimum_diagonal hk A hopt

theorem optimum_homology {k n q : ℕ} (hk : 0 < k) (A : Alignment k n q)
    (hopt : spCost A = optimumCost k q) (i j : Fin k)
    (p r : Fin (wordLength k n q)) :
    Homologous A i j p r ↔ p = r := by
  exact HomologyInstability.optimum_homology hk A hopt i j p r

theorem distinct_input_rows {k n q : ℕ} (hq : 0 < q) (i j : Fin k)
    (hij : i ≠ j) : word k n q i ≠ word k n q j := by
  exact HomologyInstability.distinct_input_rows hq i j hij

theorem diagonal_cost {k : ℕ} (hk : 0 < k) (n q : ℕ) :
    spCost (diagonalAlignment hk n q) = optimumCost k q := by
  exact HomologyInstability.diagonal_cost hk n q

theorem shifted_pair_cost {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n)
    (hq : 0 < q) (i j : Fin k) (hij : i ≤ j) :
    pairCost ((shiftedAlignment (q := q) hk hn).cell i)
      ((shiftedAlignment (q := q) hk hn).cell j) = (q + 1) * (j.val - i.val) := by
  exact HomologyInstability.shifted_pair_cost hk hn hq i j hij

theorem shifted_cost {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) (hq : 0 < q) :
    spCost (shiftedAlignment (q := q) hk hn) = (q + 1) * spread k := by
  exact HomologyInstability.shifted_cost hk hn hq

theorem shifted_retained_iff {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n)
    (i j : Fin k) (hij : i ≠ j) (p : Fin (wordLength k n q)) :
    Homologous (shiftedAlignment hk hn) i j p p ↔ False := by
  exact HomologyInstability.shifted_retained_iff hk hn i j hij p

theorem shifted_retained {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) :
    retainedPairs (shiftedAlignment (q := q) hk hn) = 0 := by
  exact HomologyInstability.shifted_retained hk hn

theorem shifted_lost {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) :
    lostPairs (shiftedAlignment (q := q) hk hn) = referencePairs k n q := by
  exact HomologyInstability.shifted_lost hk hn

theorem optimum_positive {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    0 < optimumCost k q := by
  exact HomologyInstability.optimum_positive hk hq

theorem reference_positive {k n q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    0 < referencePairs k n q := by
  exact HomologyInstability.reference_positive hk hq

theorem arbitrary_precision_obstruction (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ∃ A : Alignment k (k - 1) r,
      r * spCost A = (r + 1) * optimumCost k r ∧
      lostPairs A = referencePairs k (k - 1) r ∧
      0 < optimumCost k r ∧ 0 < referencePairs k (k - 1) r ∧
      (∀ B : Alignment k (k - 1) r, optimumCost k r ≤ spCost B) ∧
      (∀ B : Alignment k (k - 1) r, spCost B = optimumCost k r → Diagonal B) ∧
      (∀ i j : Fin k, i ≠ j → word k (k - 1) r i ≠ word k (k - 1) r j) := by
  exact HomologyInstability.arbitrary_precision_obstruction k r hk hr

end HomologyInstabilityChallenge
