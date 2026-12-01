import TripletRealization.Certificates

namespace TripletRealization

/-- Eight vertices satisfy all graph hypotheses in the 2018 question, while
their triangles cannot cover the interior vertices of any binary tree. -/
theorem eight_vertex_obstruction :
    Simple graph8 ∧ TwoConnected graph8 ∧ TriangularDecomposition graph8 ∧
    ∀ T : BinaryShape, T.leaves + 1 = 8 →
      ∀ median : {t // t ∈ triangles graph8} → Fin T.inner,
        ¬ Function.Surjective median := by
  refine ⟨graph8_simple, graph8_twoConnected, graph8_decomposition, ?_⟩
  intro T hT median
  apply no_cover_by_cardinality _ T hT median
  rw [graph8_triangle_count]
  decide

/-- The count-repaired example has all the same graph hypotheses and exactly
n-2 triangles, but violates the necessary local Hall inequality. -/
theorem repaired_count_obstruction :
    Simple graph21 ∧ TwoConnected graph21 ∧ TriangularDecomposition graph21 ∧
    (triangles graph21).card = 21 - 2 ∧
    ¬ HallSurplusTwo (triangles graph21) := by
  refine ⟨graph21_simple, graph21_twoConnected, graph21_decomposition,
    graph21_triangle_count, ?_⟩
  apply not_hall_of_witness obstruction21_subset obstruction21_nonempty
  rw [obstruction21_counts.1, obstruction21_counts.2]
  decide

theorem repaired_local_capacity :
    ∀ T : BinaryShape, T.leaves + 1 = 15 →
      ∀ median : {t // t ∈ obstruction21} → Fin T.inner,
        ¬ Function.Injective median := by
  intro T hT median
  apply no_local_injection obstruction21 _ T _ median
  · rw [obstruction21_counts.1, obstruction21_counts.2]
    decide
  · simpa [obstruction21_counts.2] using hT

theorem repaired_no_realization (R : Graph 21 → Prop)
    (hmedian : MedianHallPrinciple R) : ¬ R graph21 := by
  intro h
  exact repaired_count_obstruction.2.2.2.2 (hmedian graph21 h)

/-- No deletion-pair matching certificate exists for the repaired example. -/
theorem repaired_matching_obstruction :
    ¬ PairDeletedHall (triangles graph21) := by
  intro h
  have hhall := (hall_iff_pair_deleted (G := graph21) (C := triangles graph21)
    (fun _ h => h)).mpr h
  exact repaired_count_obstruction.2.2.2.2 hhall

end TripletRealization
