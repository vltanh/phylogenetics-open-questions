import BlockInversionMedian.Defs

set_option autoImplicit false

namespace BlockInversionMedian

/-- Lemma 1, the alternating-cycle bound on signed reversal distance. -/
theorem cycle_bound_le_distance (n : ℕ) (a b : Genome)
    (ha : Valid n a) (hb : Valid n b) : cycleBound a b ≤ distance a b := by
  -- A signed reversal changes the component count by at most one.
  sorry

/-- Lemma 1, summing the three triangle inequalities. -/
theorem lower_bound_le_optimum (n : ℕ) (a b c : Genome)
    (ha : Valid n a) (hb : Valid n b) (hc : Valid n c) :
    lowerBound a b c ≤ optimumOn (labelsOfSize n) a b c := by
  -- Establish reachability and triangle inequalities for minimal walks.
  sorry

/-- Theorem 2, the recurrence recovers exactly the best local-path score. -/
theorem recurrence_minimizes (n width : ℕ) (a b c : Genome)
    (ha : Valid n a) (hb : Valid n b) (hc : Valid n c) (hw : 0 < width) :
    ∃ values : ℕ → Option ℕ, Recurrence a b c width values ∧
      (values n = none ↔ ¬ ∃ (parts : List Genome) (cost : ℕ),
        LocalPieces a b c width n parts cost) ∧
      ∀ u : ℕ, values n = some u →
        (∃ parts : List Genome, LocalPieces a b c width n parts u) ∧
        ∀ (parts : List Genome) (k : ℕ), LocalPieces a b c width n parts k → u ≤ k := by
  -- Induct on the end cut, attaching one minimizing feasible block.
  sorry

/-- Theorem 2, the bounds apply to every assembled candidate. -/
theorem assembled_certificate (n width u : ℕ) (a b c : Genome) (parts : List Genome)
    (ha : Valid n a) (hb : Valid n b) (hc : Valid n c)
    (hparts : LocalPieces a b c width n parts u) :
    let opt := optimumOn (labelsOfSize n) a b c
    let lower := lowerBound a b c
    let x := parts.flatten
    Valid n x ∧ lower ≤ opt ∧ opt ≤ score a b c x ∧ score a b c x ≤ u ∧
      score a b c x - opt ≤ u - lower ∧ (lower = u → score a b c x = opt) := by
  -- Replay all local walks with offsets and apply Lemma 1.
  sorry

/-- Theorem 3, a family whose pairwise distances grow at fixed width. -/
theorem width_three_family (m : ℕ) (hm : 0 < m) :
    let a := familyA m
    let b := familyB m
    let c := familyC m
    Valid (4 * m) a ∧ Valid (4 * m) b ∧ Valid (4 * m) c ∧
      distance a b = 2 * m ∧ distance a c = 2 * m ∧ distance b c = 2 * m ∧
      lowerBound a b c = 3 * m ∧
      (∃ parts : List Genome, LocalPieces a b c 3 (4 * m) parts (3 * m)) ∧
      (∀ (parts : List Genome) (k : ℕ), LocalPieces a b c 3 (4 * m) parts k → 3 * m ≤ k) := by
  -- The common separators split cycles, and the displayed block costs equal three.
  sorry

end BlockInversionMedian
