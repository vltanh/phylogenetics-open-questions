module
public import B2Max.Defs
public noncomputable section

namespace B2Max

/-- Forgetting child order identifies precisely the trees with equal sorted codes. -/
theorem code_iff (s t : Tree) : code s = code t ↔ Iso s t := by
  -- Induct on total size. A permutation of equal child codes can be matched positionwise.
  sorry

/-- A unary-free tree with n leaves has at most 2n−1 vertices. -/
theorem finite_max_codes (binary : Bool) (n : ℕ) : (maxCodes binary n).Finite := by
  -- Encode a plane traversal of bounded size and outdegrees bounded by n.
  sorry

/-- Theorem 1, entropy maximization and the unit-leaf same-tree condition. -/
theorem maximum_iff_same {t : Tree} (ht : valid false t) :
    IsMax false (leaves t) t ↔ same t := by
  -- Uniform leaf probability is necessary and sufficient by strict log concavity
  -- and the n-leaf star. A child of a d-fork then contains n/d leaves.
  sorry

theorem count_one (binary : Bool) : count binary 1 = 1 := by
  -- The leaf is the unique valid tree with one leaf, for either branching convention.
  sorry

/-- Theorem 1, Wiseman's divisor formula under the B2 identification. -/
theorem count_step (n : ℕ) (hn : 1 < n) : count false n = divisorSum (count false) n := by
  -- Classify roots by d and biject their children with multisets of size d
  -- of the n/d-leaf extremizers. Distinct d are disjoint.
  sorry

/-- Theorem 2, initial conditions for the refinement by height. -/
theorem height_one (H : ℕ) : countLE 1 H = 1 := by
  -- The only valid tree with one leaf has height zero.
  sorry

theorem height_zero (n : ℕ) (hn : 1 < n) : countLE n 0 = 0 := by
  -- Only the leaf has height zero.
  sorry

/-- Theorem 2, the child types have height at most H. -/
theorem height_step (n H : ℕ) (hn : 1 < n) :
    countLE n (H+1) = divisorSum (fun m => countLE m H) n := by
  -- Apply the same root decomposition to the height-bounded child multisets.
  sorry

/-- Theorem 2, the support of the exact height distribution. -/
theorem height_support (n H : ℕ) (hn : 1 < n) :
    (∃ t, IsMax false n t ∧ height t = H) ↔ 1 ≤ H ∧ H ≤ n.primeFactorsList.length := by
  -- A root-to-leaf degree product is n. Conversely group prime factors into H
  -- nonempty factors and build a tree with these levelwise degrees.
  sorry

/-- Corollary 3, uniqueness. -/
theorem unique_iff (n : ℕ) (hn : 0 < n) : count false n = 1 ↔ n = 1 ∨ n.Prime := by
  -- A composite admits heights one and two, and a prime admits only the star.
  sorry

/-- Corollary 3, small prime factorizations. -/
theorem semiprime_count (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    count false (p*q) = 3 := by
  -- The three possible degrees p, q and p*q contribute one each.
  sorry

theorem prime_power_counts (p : ℕ) (hp : p.Prime) :
    count false (p^2) = 2 ∧ count false (p^3) = p+3 := by
  -- Substitute the divisor lists and stars-and-bars counts in count_step.
  sorry

/-- Theorem 4, the closed matrix sum for all positive binary leaf counts. -/
theorem binary_closed (n : ℕ) (hn : 0 < n) :
    count true n = closed n.log2 (offset n) := by
  -- Bienvenu et al., Theorem 2.3(ii), identifies the marked perfect tree.
  -- Compress LCA depths, reconstruct by threshold classes, then apply orbit counting.
  sorry

theorem power_of_two (h : ℕ) : count true (2^h) = 1 := by
  rw [binary_closed _ (by positivity)]
  simp [offset, Nat.log2_two_pow, closed]

end B2Max
