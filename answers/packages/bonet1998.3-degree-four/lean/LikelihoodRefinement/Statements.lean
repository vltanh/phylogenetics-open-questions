module

import LikelihoodRefinement.Defs

namespace LikelihoodRefinement

noncomputable section

theorem uniform_short_bounds {X : Type} {r l : ℕ} (hr : 2 ≤ r) (hl : 0 < l)
    (T : Tree X) (hT : complete T) (data : Alignment X r l) (obs : allObservedSomewhere data)
    (q : ℕ → ℝ)
    (box : ∀ e < edges T, shortProbability r (edges T * l) ≤ q e ∧
      q e ≤ 2 * shortProbability r (edges T * l)) :
    let B := edges T * l
    let s := parsimony (by omega : 0 < r) T data
    (1 / 2) * (shortProbability r B) ^ s ≤ normalizedAlignment q T data ∧
      normalizedAlignment q T data ≤ (2 * (r : ℝ)) ^ B * (shortProbability r B) ^ s := by
  sorry

theorem short_preserves_strict_order {X : Type} {r l : ℕ} (hr : 2 ≤ r) (hl : 0 < l)
    (T U : Tree X) (hT : complete T) (hU : complete U) (hE : edges T = edges U)
    (data : Alignment X r l) (obs : allObservedSomewhere data) (q p : ℕ → ℝ)
    (qBox : ∀ e < edges T, shortProbability r (edges T * l) ≤ q e ∧
      q e ≤ 2 * shortProbability r (edges T * l))
    (pBox : ∀ e < edges U, shortProbability r (edges U * l) ≤ p e ∧
      p e ≤ 2 * shortProbability r (edges U * l))
    (comparison : parsimony (by omega : 0 < r) T data < parsimony (by omega : 0 < r) U data) :
    normalizedAlignment p U data < normalizedAlignment q T data := by
  sorry

theorem constant_site_controls_edge_path {X : Type} {r : ℕ} (hr : 2 ≤ r)
    (T : Tree X) (hT : complete T) (q : ℕ → ℝ) (hq : admissible r (edges T) q)
    (e : ℕ) (he : e < edges T) :
    normalizedSite q T (fun _ => some (⟨0, by omega⟩ : Fin r)) ≤ 1 - ((r : ℝ) - 1) * q e := by
  sorry

theorem uniform_padding_bounds {X : Type} {r l : ℕ} (hr : 2 ≤ r) (hl : 0 < l)
    (T : Tree X) (hT : complete T) (data : Alignment X r l) (obs : allObservedSomewhere data)
    (D : ℕ) (hD : 10 ≤ D) :
    let s := parsimony (by omega : 0 < r) T data
    let N := (scaleBase r (edges T) l) ^ D
    let denominator := Real.log ((N + l : ℕ) : ℝ)
    (1 - paddingDeficit D) * s ≤ profileCost (by omega : 0 < r) T data N / denominator ∧
      profileCost (by omega : 0 < r) T data N / denominator ≤ (1 + 5 / (D : ℝ)) * s := by
  sorry

theorem encoded_padding_preserves_strict_order {X : Type} {r l : ℕ}
    (hr : 2 ≤ r) (hl : 0 < l) (T U : Tree X) (hT : complete T) (hU : complete U)
    (hE : edges T = edges U) (data : Alignment X r l) (obs : allObservedSomewhere data)
    (comparison : parsimony (by omega : 0 < r) T data < parsimony (by omega : 0 < r) U data) :
    let padding := (scaleBase r (edges T) l) ^ paddingExponent (edges T * l)
    profileCost (by omega : 0 < r) T data padding < profileCost (by omega : 0 < r) U data padding := by
  sorry

theorem sparse_score_identity {n : ℕ} (G : Finset (Fin n × Fin n))
    (ordered : ∀ e ∈ G, e.1 < e.2) (choice : Fin n → Resolution) :
    sparseScore G choice + (selected choice).card =
      sparseBaseline G + (activeEdges G choice).card := by
  sorry

theorem sparse_independent_set_extraction {n : ℕ} (G : Finset (Fin n × Fin n))
    (ordered : ∀ e ∈ G, e.1 < e.2) (choice : Fin n → Resolution) :
    ∃ S : Finset (Fin n), independentIn G S ∧ sparseBaseline G ≤ sparseScore G choice + S.card := by
  sorry

theorem sparse_independent_set_realization {n : ℕ} (G : Finset (Fin n × Fin n))
    (ordered : ∀ e ∈ G, e.1 < e.2) (S : Finset (Fin n)) (independent : independentIn G S) :
    ∃ choice : Fin n → Resolution, sparseScore G choice + S.card = sparseBaseline G := by
  sorry

end
end LikelihoodRefinement
