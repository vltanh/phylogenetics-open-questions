import ColouredEdges.Model

open ColouredEdges
open scoped BigOperators

namespace ColouredEdgesChallenge

theorem star_tables_identify (M N : BlockModel r s) (d : ℕ)
    (_hr : 2 ≤ r) (_hs : 2 ≤ s) (hM : valid M) (_hN : valid N)
    (hrank : fullStarRank M d) (h : sameMarginals M N d) :
    sameParameters M N := by
  sorry

theorem star_gram_rules_out_fewer_groups (M : BlockModel r s) (N : BlockModel r' s)
    (d : ℕ) (hprior : ∀ a, 0 < M.prior a) (hrank : fullStarRank M d)
    (hgram : ∀ u v : Word d s, gram M u v = gram N u v) : r ≤ r' := by
  sorry

theorem additive_profile_realization (prior : Fin r → ℝ) (profile : Fin r → Fin s → ℝ)
    (lo : ℝ) (hprior : ∀ a, 0 < prior a) (hmass : ∑ a, prior a = 1)
    (hprofile : ∀ a, ∑ c, profile a c = 1)
    (hclose : ∀ a c, lo < profile a c ∧ profile a c ≤ 2 * lo) :
    valid (additiveBlockModel prior profile) ∧
      (∀ a b c, 0 < (additiveBlockModel prior profile).edge a b c) ∧
      signature (additiveBlockModel prior profile) = profile := by
  sorry

theorem distinct_signatures_full_rank (M : BlockModel r s)
    (_hr : 2 ≤ r) (_hs : 2 ≤ s) (hM : valid M)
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
