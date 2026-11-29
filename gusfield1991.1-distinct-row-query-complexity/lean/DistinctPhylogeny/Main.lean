module

public import DistinctPhylogeny.Count
public import DistinctPhylogeny.Dimension

@[expose] public section

namespace DistinctPhylogeny

theorem staircase_sensitive (k e : ℕ) :
    ∀ p ∈ criticalCells k e,
      DistinctRows (flip (staircase k e) p) ∧ ¬Compatible (flip (staircase k e) p) := by
  intro p hp
  have hcrit : Critical p := (Finset.mem_filter.mp hp).2
  exact ⟨critical_flip_distinct p hcrit, critical_flip_incompatible p hcrit⟩

theorem staircase_hard_family (k e : ℕ) :
    DistinctRows (staircase k e) ∧ Compatible (staircase k e) ∧
      (criticalCells k e).card + 1 = (k + 2 + e) * (k + 1) ∧
      ∀ p ∈ criticalCells k e,
        DistinctRows (flip (staircase k e) p) ∧ ¬Compatible (flip (staircase k e) p) := by
  exact ⟨staircase_distinct k e, staircase_compatible k e,
    criticalCells_count k e, staircase_sensitive k e⟩

theorem certificate_lower_bound (k e : ℕ) (S : Finset (Cols k e × Rows k))
    (hS : PositiveCertificate (staircase k e) S) :
    (k + 2 + e) * (k + 1) ≤ S.card + 1 := by
  have hsub := sensitive_subset_certificate (staircase k e) (criticalCells k e) S
    (staircase_sensitive k e) hS
  have hcard := Finset.card_le_card hsub
  have hcount := criticalCells_count k e
  omega

theorem deterministic_lower_bound (k e : ℕ) (T : QueryTree (Cols k e × Rows k))
    (hT : Correct T) :
    (k + 2 + e) * (k + 1) ≤ (T.probes (input (staircase k e))).card + 1 := by
  exact certificate_lower_bound k e _
    (correct_probes_certificate T hT _ (staircase_distinct k e) (staircase_compatible k e))

theorem deterministic_uniform_lower_bound (k e : ℕ)
    (T : QueryTree (Cols k e × Rows k)) (hT : Correct T) :
    (k + 3) * (k + 2 + e) ≤ 6 * (T.probes (input (staircase k e))).card := by
  have hs := sensitive_query_bound T hT _ (staircase_distinct k e)
    (staircase_compatible k e) _ (staircase_sensitive k e)
  exact (criticalCells_sixth k e).trans (Nat.mul_le_mul_left 6 hs)

end DistinctPhylogeny
