import BlockInversionMedian.Results

set_option autoImplicit false

namespace BlockInversionMedianChallenge

open BlockInversionMedian

/-- Lemma 1, the alternating-cycle bound on signed reversal distance. -/
theorem cycle_bound_le_distance (n : ℕ) (a b : Genome)
    (ha : Valid n a) (hb : Valid n b) : cycleBound a b ≤ distance a b := by
  exact BlockInversionMedian.cycle_bound_le_distance n a b ha hb

/-- Lemma 1, summing the three triangle inequalities. -/
theorem lower_bound_le_optimum (n : ℕ) (a b c : Genome)
    (ha : Valid n a) (hb : Valid n b) (hc : Valid n c) :
    lowerBound a b c ≤ optimumOn (labelsOfSize n) a b c := by
  exact BlockInversionMedian.lower_bound_le_optimum n a b c ha hb hc

/-- Theorem 2, the recurrence recovers exactly the best local-path score. -/
theorem recurrence_minimizes (n width : ℕ) (a b c : Genome)
    (ha : Valid n a) (hb : Valid n b) (hc : Valid n c) (hw : 0 < width) :
    ∃ values : ℕ → Option ℕ, Recurrence a b c width values ∧
      (values n = none ↔ ¬ ∃ (parts : List Genome) (cost : ℕ),
        LocalPieces a b c width n parts cost) ∧
      ∀ u : ℕ, values n = some u →
        (∃ parts : List Genome, LocalPieces a b c width n parts u) ∧
        ∀ (parts : List Genome) (k : ℕ), LocalPieces a b c width n parts k → u ≤ k := by
  exact BlockInversionMedian.recurrence_minimizes n width a b c ha hb hc hw

/-- Theorem 2, the bounds apply to every assembled candidate. -/
theorem assembled_certificate (n width u : ℕ) (a b c : Genome) (parts : List Genome)
    (ha : Valid n a) (hb : Valid n b) (hc : Valid n c)
    (hparts : LocalPieces a b c width n parts u) :
    let opt := optimumOn (labelsOfSize n) a b c
    let lower := lowerBound a b c
    let x := parts.flatten
    Valid n x ∧ lower ≤ opt ∧ opt ≤ score a b c x ∧ score a b c x ≤ u ∧
      score a b c x - opt ≤ u - lower ∧ (lower = u → score a b c x = opt) := by
  exact BlockInversionMedian.assembled_certificate n width u a b c parts ha hb hc hparts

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
  exact BlockInversionMedian.width_three_family m hm

end BlockInversionMedianChallenge
