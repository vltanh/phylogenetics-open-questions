import TemporalAugmentation.Results

open scoped BigOperators

namespace TemporalAugmentationChallenge

open TemporalAugmentation

theorem score_one_projection {n : ℕ} (H : Finset (Arc n)) (S : Finset (Port n))
    (hH : feasible H) (hsize : H.card ≤ transferLimit n) (hS : S.Nonempty)
    (hsite : explainAtMost H S 1) :
    connectedTopic H S := by
  exact @TemporalAugmentation.score_one_projection

theorem cover_from_augmentation {n : ℕ} (E : GraphEdges n) (H : Finset (Arc n))
    (hE : simpleGraph E) (hH : feasible H) (hsize : H.card ≤ transferLimit n)
    (hscore : explainsAlignment E H (2 * E.card)) :
    cover E (projectedCover H) ∧ E.card + (projectedCover H).card ≤ H.card := by
  exact @TemporalAugmentation.cover_from_augmentation

theorem augmentation_from_cover {n : ℕ} (E : GraphEdges n) (C : Finset (Fin n))
    (hE : simpleGraph E) (hC : cover E C) :
    ∃ H : Finset (Arc n), feasible H ∧
      (∀ e ∈ H, ∃ u v : Port n, e = (Vertex.port u, Vertex.port v)) ∧
      explainsAlignment E H (2 * E.card) ∧ H.card = E.card + C.card := by
  exact @TemporalAugmentation.augmentation_from_cover

theorem decision_reduction {n : ℕ} (E : GraphEdges n) (k : ℕ)
    (hE : simpleGraph E) (hk : k ≤ n) :
    (∃ C, cover E C ∧ C.card ≤ k) ↔
    ∃ H, feasible H ∧ explainsAlignment E H (2 * E.card) ∧ H.card ≤ E.card + k := by
  exact @TemporalAugmentation.decision_reduction

theorem transfer_optimum {n : ℕ} (E : GraphEdges n) (τ : ℕ)
    (hE : simpleGraph E) (hmin : minimumCoverSize E τ) :
    minimumTransfers E (E.card + τ) := by
  exact @TemporalAugmentation.transfer_optimum

theorem transfer_approximation_bounds {n : ℕ} (E : GraphEdges n) (τ : ℕ)
    (hE : simpleGraph E) (hdeg : allDegreesAtMost E 3)
    (hmin : minimumCoverSize E τ) :
    E.card + τ ≤ 4 * τ ∧
    ∀ H, feasible H → explainsAlignment E H (2 * E.card) →
      ∃ C, cover E C ∧ C.card - τ ≤ H.card - (E.card + τ) := by
  exact @TemporalAugmentation.transfer_approximation_bounds

end TemporalAugmentationChallenge
