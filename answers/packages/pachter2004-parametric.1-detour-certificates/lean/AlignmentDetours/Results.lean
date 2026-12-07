module
public import AlignmentDetours.Potentials

public section

namespace AlignmentDetours

theorem retained_path_count {ell : ℕ} (x y : List (Fin ell)) (p : List Vertex) :
    pathCount (retainedLabel x y) p = restrictSummary (pathCount (fullLabel x y) p) := by
  induction p with
  | nil => rfl
  | cons u p ih =>
      cases p with
      | nil => rfl
      | cons v p =>
          funext j
          exact congrArg (fun z : Summary (Coord ell) => retainedLabel x y u v j + z j) ih

theorem realizable_iff_detour_hull {O J V : Type} [Fintype J]
    (edge : O → V → V → Prop) (label : O → V → V → Summary J) (s t : V)
    (chosen : O → List V) (hc : ∀ z, AlignmentPath (edge z) s t (chosen z))
    (hf : (detourRows edge label chosen).Finite)
    (decompose : ∀ z p, AlignmentPath (edge z) s t p →
      pathCount (label z) p ≠ pathCount (label z) (chosen z) →
      ∃ pieces : List (Summary J), pieces ≠ [] ∧
        (∀ d ∈ pieces, DetourDifference (edge z) (label z) (chosen z) d) ∧
        pieces.sum = pathCount (label z) p - pathCount (label z) (chosen z)) :
    Realizable edge label s t chosen ↔
      (0 : J → ℝ) ∉ convexHull ℝ (realSummary '' detourRows edge label chosen) := by
  rw [← strict_cost_iff_hull_omits_zero _ hf]
  refine ⟨realizable_detour_costs edge label s t chosen hc, ?_⟩
  rintro ⟨w,hw⟩
  refine ⟨w, fun z p hp hn => ?_⟩
  obtain ⟨parts, ne, spec, eq⟩ := decompose z p hp hn
  rw [← eq]
  have pos (ds : List (Summary J)) (hn : ds ≠ [])
      (hs : ∀ d ∈ ds, 0 < cost w d) : 0 < cost w ds.sum := by
    induction ds with
    | nil => exact (hn rfl).elim
    | cons d ds ih =>
        rw [List.sum_cons, cost_add]
        have hd := hs d (List.mem_cons_self ..)
        by_cases h : ds = []
        · simpa [h,cost] using hd
        · exact add_pos hd (ih h fun c hc => hs c (List.mem_cons_of_mem _ hc))
  exact pos parts ne (fun d hd => hw d ⟨z,spec d hd⟩)

end AlignmentDetours
