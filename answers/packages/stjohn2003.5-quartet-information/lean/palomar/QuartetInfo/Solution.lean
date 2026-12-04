module

public import QuartetInfo.Main

@[expose] public section

namespace QuartetInfoChallenge

open QuartetInfo

/-- Theorem 1, contrast kernel and sparse inversion. -/
theorem sparse_contrasts {n : ℕ} (hn : 4 ≤ n) (d e : Dissimilarity n) :
    (SameContrasts d e ↔ IsPendant (d - e)) ∧
    reconstruct (sparse d) = normalized d ∧
    Fintype.card (Coordinate n) = n * (n - 3) / 2 := by
  exact QuartetInfo.sparse_contrasts hn d e

/-- Theorem 1, identical contrasts give identical merge sequences. -/
theorem nj_from_contrasts {n : ℕ} (hn : 4 ≤ n) (tie : TieRule n)
    (d e : Dissimilarity n) (h : SameContrasts d e) :
    njTrace tie d = njTrace tie e := by
  exact QuartetInfo.nj_from_contrasts hn tie d e h

/-- Theorem 1, necessity for any linear statistic valid on strict metrics. -/
theorem linear_rank_lower {n : ℕ} (hn : 4 ≤ n) {V : Type}
    [AddCommGroup V] [Module ℝ V] (tie : TieRule n)
    (L : Dissimilarity n →ₗ[ℝ] V)
    (recover : ∀ d e, StrictMetric d → StrictMetric e → L d = L e →
      njTopology tie d = njTopology tie e) :
    (∀ e, L e = 0 → IsPendant e) ∧
    n * (n - 3) / 2 ≤ Module.finrank ℝ L.range := by
  exact QuartetInfo.linear_rank_lower hn tie L recover

/-- At four leaves a ranking determines the topology whenever it is strict. -/
theorem four_taxon_ranks (tie : TieRule 4) (d e : Dissimilarity 4)
    (hd : StrictRanks d) (h : SameRanks d e) :
    njTopology tie d = njTopology tie e := by
  exact QuartetInfo.four_taxon_ranks tie d e hd h

/-- Theorems 2 and 3, the same finite witnesses separate NJ and likelihood. -/
theorem finite_alignment_witness :
    ∃ A B : Alignment (2 ^ 26),
      Correctable A ∧ Correctable B ∧
      StrictMetric (corrected A) ∧ StrictMetric (corrected B) ∧
      StrictRanks (corrected A) ∧ StrictRanks (corrected B) ∧
      SameRanks (corrected A) (corrected B) ∧
      (∀ tie : TieRule 5,
        njTopology tie (corrected A) = cherryTopology 0 2 3 4 ∧
        njTopology tie (corrected B) = cherryTopology 0 2 1 3) ∧
      likelihood true A < likelihood false A ∧
      likelihood false B < likelihood true B := by
  exact QuartetInfo.finite_alignment_witness

/-- Theorem 3, every completion of the hard ranking statistic loses Bayes accuracy. -/
theorem strict_bayes_gap {Y : Type} [Fintype Y]
    (statistic : Alignment (2 ^ 26) → Y) (h : RankBased statistic) :
    summarySuccess statistic < fullSuccess (2 ^ 26) := by
  exact QuartetInfo.strict_bayes_gap statistic h

end QuartetInfoChallenge
