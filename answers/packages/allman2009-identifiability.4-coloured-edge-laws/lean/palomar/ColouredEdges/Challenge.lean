import ColouredEdges.Model

open ColouredEdges
open scoped BigOperators

namespace ColouredEdgesChallenge

theorem star_tables_identify (M M' : BlockModel r s) (d : ℕ)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hM : valid M) (hM' : valid M')
    (hrank : fullStarRank M d) (h : sameMarginals M M' d) :
    sameParameters M M' := by
  sorry

theorem graph_marginal_identification (M M' : BlockModel r s) (d : ℕ)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hM : valid M) (hM' : valid M')
    (hrank : fullStarRank M d)
    (h : ∀ X : Edge (2 * d + 2) → Fin s, graphLaw M X = graphLaw M' X) :
    sameParameters M M' := by
  sorry

theorem graph_rules_out_fewer_groups (M : BlockModel r s) (M' : BlockModel r' s)
    (d : ℕ) (hM : valid M) (hM' : valid M') (hrank : fullStarRank M d)
    (h : ∀ X : Edge (2 * d + 2) → Fin s, graphLaw M X = graphLaw M' X) :
    r ≤ r' := by
  sorry

theorem positive_full_rank_witness (π : Fin r → ℝ) (d : ℕ)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hπ : ∀ a, 0 < π a) (hm : ∑ a, π a = 1)
    (hsize : r ≤ (d + s - 1).choose (s - 1)) :
    ∃ M : BlockModel r s, M.prior = π ∧ valid M ∧
      (∀ a b c, 0 < M.edge a b c) ∧ fullStarRank M d := by
  sorry

theorem distinct_signatures_full_rank (M : BlockModel r s)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hM : valid M)
    (h : Function.Injective (signature M)) :
    fullStarRank M (r - 1) := by
  sorry

theorem coarsening_preserves_row_rank (M : BlockModel r s) (n : ℕ)
    (collapse : Fin s → Bool)
    (h : Function.Injective (fun z : (Fin n → Fin r) → ℝ => fun Y : Edge n → Bool =>
      ∑ a : Fin n → Fin r, z a * conditionalCoarsened M collapse a Y)) :
    Function.Injective (fun z : (Fin n → Fin r) → ℝ => fun X : Edge n → Fin s =>
      ∑ a : Fin n → Fin r, z a * conditionalColours M a X) := by
  sorry

end ColouredEdgesChallenge
