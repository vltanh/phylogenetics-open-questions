module

public import QuartetDominance.Defs

public section

namespace QuartetDominance

open scoped BigOperators

theorem signed_triplets (a b c : Fin 4) (hab : a < b) (hbc : b < c)
    (r : Fin 3) :
    (plusShapes.filter (fun t => signature t a b c == r)).length =
      (minusShapes.filter (fun t => signature t a b c == r)).length := by
  sorry

theorem signed_quartet (r : Fin 3) :
    ((plusShapes.filter (fun t => quartetCode t 0 1 2 3 == r)).length : ℤ) -
      (minusShapes.filter (fun t => quartetCode t 0 1 2 3 == r)).length =
      (if r = 0 then 2 else -1) := by
  sorry

theorem five_taxon_block :
    (fiveShapes.filter (fun t => decide (0 ≤ blockScore t))).map blockWord =
      [[0, 0, 0, 0, 0]] := by
  sorry

theorem combined_margins {n : ℕ} (w : Weights n) (R : Quad n) (k : Fin 3) :
    (∑ Q : Quad n, ∑ j : Fin 3, w Q j *
      (if Q = R then (if j = k then 2 else -1) else 0)) =
      3 * w R k - ∑ j : Fin 3, w R j := by
  sorry

theorem moment_curve_basis {F : Type} [Field F] (x : Fin 4 → F)
    (distinct : Function.Injective x) : (Matrix.vandermonde x).det ≠ 0 := by
  sorry

theorem realized_rank {n : ℕ} {P : Profile n} {w : Weights n} {b : ℤ}
    (h : realizes P w b) (t : Topology n) :
    achievesMiddle P t ↔ rankedMiddle w t := by
  sorry

theorem realized_score_difference {n : ℕ} {P : Profile n} {w : Weights n} {b : ℤ}
    (h : realizes P w b) (s t : Topology n) :
    (score P t : ℤ) - score P s = 3 * (weightedScore w t - weightedScore w s) := by
  sorry

theorem realized_witness {n : ℕ} {P : Profile n} {w : Weights n} {b : ℤ}
    (h : realizes P w b) (t : Topology n) (code : ∀ Q, t.val Q = 0)
    (middle : rankedMiddle w t) (unique : ∀ s : Topology n, s ≠ t →
      weightedScore w s < weightedScore w t) : witness P := by
  sorry

theorem profile_size_bound (n debt bound : ℕ)
    (hDebt : debt ≤ 3 * (32 * n ^ 5)) (hBound : bound ≤ debt * (2 * n) ^ 12) :
    bound ≤ 393216 * n ^ 17 := by
  sorry

end QuartetDominance
