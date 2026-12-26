module

public import DistinctPhylogeny.Randomized

@[expose] public section

namespace DistinctPhylogenyChallenge
open DistinctPhylogeny

theorem staircase_hard_family (k e : ℕ) :
    DistinctRows (staircase k e) ∧ Compatible (staircase k e) ∧
      (criticalCells k e).card + 1 = (k + 2 + e) * (k + 1) ∧
      ∀ p ∈ criticalCells k e,
        DistinctRows (flip (staircase k e) p) ∧ ¬Compatible (flip (staircase k e) p) := by
  exact DistinctPhylogeny.staircase_hard_family k e

theorem certificate_lower_bound (k e : ℕ) (S : Finset (Cols k e × Rows k))
    (hS : PositiveCertificate (staircase k e) S) :
    (k + 2 + e) * (k + 1) ≤ S.card + 1 := by
  exact DistinctPhylogeny.certificate_lower_bound k e S hS

theorem deterministic_lower_bound (k e : ℕ) (T : QueryTree (Cols k e × Rows k))
    (hT : Correct T) :
    (k + 2 + e) * (k + 1) ≤ (T.probes (input (staircase k e))).card + 1 := by
  exact DistinctPhylogeny.deterministic_lower_bound k e T hT

theorem deterministic_uniform_lower_bound (k e : ℕ)
    (T : QueryTree (Cols k e × Rows k)) (hT : Correct T) :
    (k + 3) * (k + 2 + e) ≤ 6 * (T.probes (input (staircase k e))).card := by
  exact DistinctPhylogeny.deterministic_uniform_lower_bound k e T hT

theorem randomized_lower_bound {S : Type*} [Fintype S] (k e err : ℕ)
    (F : S → QueryTree (Cols k e × Rows k)) (hF : ErrorBound F err) :
    Fintype.card S * ((k + 2 + e) * (k + 1) - 1) ≤
      totalProbes F (input (staircase k e)) +
        (err + err) * ((k + 2 + e) * (k + 1) - 1) := by
  exact DistinctPhylogeny.randomized_lower_bound k e err F hF

theorem randomized_one_third_lower_bound {S : Type*} [Fintype S] (k e err : ℕ)
    (F : S → QueryTree (Cols k e × Rows k)) (hF : ErrorBound F err)
    (herr : 3 * err ≤ Fintype.card S) :
    Fintype.card S * ((k + 2 + e) * (k + 1) - 1) ≤
      3 * totalProbes F (input (staircase k e)) := by
  exact DistinctPhylogeny.randomized_one_third_lower_bound k e err F hF herr

theorem distinct_compatible_dimension {R C : Type*} [Fintype R] [Fintype C]
    (M : Data R C) (hM : Compatible M) (hd : DistinctRows M) :
    Fintype.card R ≤ Fintype.card C + 1 := by
  exact DistinctPhylogeny.distinct_compatible_dimension M hM hd

theorem at_most_two_rows_compatible {R C : Type*} [Fintype R]
    (M : Data R C) (hsize : Fintype.card R ≤ 2) : Compatible M := by
  exact DistinctPhylogeny.at_most_two_rows_compatible M hsize

end DistinctPhylogenyChallenge
