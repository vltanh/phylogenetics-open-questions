import SparseConsensus.Main

/-! Proofs of the independent Challenge statements. -/

open scoped Classical

namespace SparseConsensusChallenge

open SparseConsensus

theorem chain_weight_le_endpoint {E : Finset Point} {w : Point → ℚ}
    {l : List Point} (h : IsChain E l) :
    ∀ p tail, l = p :: tail → chainWeight w l ≤ endpointScore E w p := by
  exact SparseConsensus.chain_weight_le_endpoint h

theorem endpoint_attained (E : Finset Point) (w : Point → ℚ) (p : Point)
    (hp : p ∈ E) :
    ∃ tail, IsChain E (p :: tail) ∧ chainWeight w (p :: tail) = endpointScore E w p := by
  exact SparseConsensus.endpoint_attained E w p hp

theorem rectangle_optimal (E : Finset Point) (w : Point → ℚ) (I J : ℕ) :
    IsGreatest {v : ℚ | ∃ l, Admissible E I J l ∧ chainWeight w l = v}
      (rectangleScore E w I J) := by
  exact SparseConsensus.rectangle_optimal E w I J

theorem sparse_dense_value (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    rectangleScore E w I J = denseScore E w I J := by
  exact SparseConsensus.sparse_dense_value E w hpos I J

theorem dense_first_iff_preferred (S : Set Point)
    (hpos : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2) (I J : ℕ) (p : Point) :
    DenseFirst S I J p ↔ Preferred S I J p := by
  exact SparseConsensus.dense_first_iff_preferred S hpos I J p

theorem preferred_unique {S : Set Point} {I J : ℕ} {p q : Point}
    (hp : Preferred S I J p) (hq : Preferred S I J q) : p = q := by
  exact SparseConsensus.preferred_unique hp hq

theorem diagonal_guard (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    (I + 1, J + 1) ∈ Maximizers E w (I + 1) (J + 1) ↔
      (I + 1, J + 1) ∈ E ∧
        denseScore E w I J + w (I + 1, J + 1) =
          denseScore E w (I + 1) (J + 1) := by
  exact SparseConsensus.diagonal_guard E w hpos I J

theorem up_guard (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ)
    (hv : 0 < denseScore E w (I + 1) (J + 1)) :
    (∃ p, Eligible (Maximizers E w (I + 1) (J + 1)) I (J + 1) p) ↔
      denseScore E w I (J + 1) = denseScore E w (I + 1) (J + 1) := by
  exact SparseConsensus.up_guard E w hpos I J hv

theorem sparse_trace_iff_dense (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) (l : List Point) :
    SparseTrace E w I J l ↔ DenseTrace E w I J l := by
  exact SparseConsensus.sparse_trace_iff_dense E w hpos I J l

theorem sparse_trace_unique {E : Finset Point} {w : Point → ℚ}
    {I J : ℕ} {l r : List Point}
    (hl : SparseTrace E w I J l) (hr : SparseTrace E w I J r) : l = r := by
  exact SparseConsensus.sparse_trace_unique hl hr

theorem sparse_trace_exists (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    ∃ l, SparseTrace E w I J l := by
  exact SparseConsensus.sparse_trace_exists E w hpos I J

theorem sparse_trace_optimal {E : Finset Point} {w : Point → ℚ}
    (hpos : PositiveCoordinates E) {I J : ℕ} {l : List Point}
    (h : SparseTrace E w I J l) :
    Admissible E I J l ∧ chainWeight w l = rectangleScore E w I J := by
  exact SparseConsensus.sparse_trace_optimal hpos h

end SparseConsensusChallenge
