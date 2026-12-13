import DiscoCount.Defs

open MeasureTheory

namespace DiscoCountChallenge
open DiscoCount

variable {Ω V L : Type*} [MeasurableSpace Ω]

theorem copy_count_similarity (P : CountProcess Ω V L) (h : BranchingLaws P) :
    0 < survival P ∧ ∀ i j, i ≠ j → similarity P i j = nodeSimilarity P (P.tree.lca i j) := by
  sorry

theorem positive_internal_increment (P : CountProcess Ω V L) (h : BranchingLaws P)
    (v w : V) (edge : P.tree.internalEdge v w) :
    nodeSimilarity P v < nodeSimilarity P w := by
  sorry

theorem positive_unfiltered_internal_length (x : InternalWingData)
    (ha : 0 < x.a) (hb : 0 < x.b) (hc : 0 < x.c) (hd : 0 < x.d)
    (hqv : 0 < x.qv) (hqv' : x.qv ≤ 1) (hqw : 0 < x.qw) (hqw' : x.qw ≤ 1) :
    0 < wingEdgeLength x := by
  sorry

theorem filtered_quartet_violation :
    let d := filteredDistance attach5 survive5
    d 0 1 + d 3 4 = 4 ∧ d 0 3 + d 1 4 = 77/12 ∧
      d 0 4 + d 1 3 = 32/5 := by
  sorry

theorem filtered_bme_improving_nni :
    let d := filteredDistance attach6 survive6
    bmeScore swapped6 d - bmeScore attach6 d =
      (-4080222881697 : ℚ) / 164961142040000 ∧
      bmeScore swapped6 d - bmeScore attach6 d < -1/50 := by
  sorry

end DiscoCountChallenge
