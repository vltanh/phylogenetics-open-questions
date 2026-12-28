module
public import AlignmentDetours.Results

public section

namespace AlignmentDetoursChallenge
open AlignmentDetours

theorem alignment_arc_increases_rank (n m : ℕ) (u v : Vertex) (h : alignmentArc n m u v) :
    vertexRank n m u < vertexRank n m v := by
  exact AlignmentDetours.alignment_arc_increases_rank n m u v h

theorem retained_path_count {ell : ℕ} (x y : List (Fin ell)) (p : List Vertex) :
    pathCount (retainedLabel x y) p = restrictSummary (pathCount (fullLabel x y) p) := by
  exact AlignmentDetours.retained_path_count x y p

theorem projection_preserves_conserved_summary {ell : ℕ} (a b : Summary (FullCoord ell))
    (hD : ∀ i, deletionTotal a i = deletionTotal b i)
    (hI : ∀ j, insertionTotal a j = insertionTotal b j)
    (hT : historyTotal a = historyTotal b) :
    restrictSummary a = restrictSummary b ↔ a = b := by
  exact AlignmentDetours.projection_preserves_conserved_summary a b hD hI hT

theorem strict_cost_iff_hull_omits_zero {J : Type} [Fintype J]
    (rows : Set (Summary J)) (finite : rows.Finite) :
    (∃ w : J → ℝ, ∀ d ∈ rows, 0 < cost w d) ↔
      (0 : J → ℝ) ∉ convexHull ℝ (realSummary '' rows) := by
  exact AlignmentDetours.strict_cost_iff_hull_omits_zero rows finite

theorem splice_difference {V J : Type} (edge : V → V → Prop) (label : V → V → Summary J)
    (s t a b : V) (before p q after : List V)
    (hp : AlignmentPath edge a b p) (hq : AlignmentPath edge a b q)
    (h : AlignmentPath edge s t (before ++ p ++ after)) :
    AlignmentPath edge s t (before ++ q ++ after) ∧
      pathCount label (before ++ q ++ after) - pathCount label (before ++ p ++ after) =
        pathCount label q - pathCount label p := by
  exact AlignmentDetours.splice_difference edge label s t a b before p q after hp hq h

theorem realizable_excludes_balanced_detours {O J V : Type} [Fintype J]
    (edge : O → V → V → Prop) (label : O → V → V → Summary J) (s t : V)
    (chosen : O → List V) (hc : ∀ z, AlignmentPath (edge z) s t (chosen z))
    (L : ℕ) (hr : Realizable edge label s t chosen) :
    ¬ Balanced (detourRows edge label chosen) L := by
  exact AlignmentDetours.realizable_excludes_balanced_detours edge label s t chosen hc L hr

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
  exact AlignmentDetours.realizable_iff_detour_hull edge label s t chosen hc hf decompose

theorem marked_balance_obstructs_cost {J : Type} [Fintype J]
    (D : Set (Summary J × Bool)) (L : ℕ) (h : MarkedBalanced D L) (w : J → ℝ) :
    ¬ ∀ r ∈ D, 0 ≤ cost w r.1 ∧ (r.2 = true → 0 < cost w r.1) := by
  exact AlignmentDetours.marked_balance_obstructs_cost D L h w

theorem two_best_survive_translation {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]
    (w : J → ℝ) (A : I → Set (Summary J)) (delta : I → Summary J)
    (hfinite : ∀ i, (A i).Finite) (v : Summary J) :
    AmongTwo w (TranslatedUnion A delta) v ↔
    AmongTwo w (TranslatedUnion (fun i => {u | AmongTwo w (A i) u}) delta) v := by
  exact AlignmentDetours.two_best_survive_translation w A delta hfinite v

theorem coordinate_potentials_imply_margin {J V : Type} [Fintype J]
    (edge : V → V → Prop) (label : V → V → Summary J) (w : J → ℝ)
    (s t : V) (chosen : List V) (L : ℕ)
    (hnonneg : ∀ u v j, edge u v → 0 ≤ label u v j)
    (hbounded : ∀ h j, AlignmentPath edge s t h → pathCount label h j ≤ (L : ℤ))
    (hpot : ∀ j, ∃ p : V × ℕ → ℝ, p (s, 0) = 0 ∧
      (∀ u v, Relation.ReflTransGen (coordinateArc edge label j L) (s, 0) u →
        coordinateArc edge label j L u v → p v ≤ p u + cost w (liftedLabel label u v)) ∧
      (∀ k, Relation.ReflTransGen (coordinateArc edge label j L) (s, 0) (t, k) →
        (k : ℤ) ≠ pathCount label chosen j → cost w (pathCount label chosen) + 1 ≤ p (t,k))) :
    ∀ h, AlignmentPath edge s t h → pathCount label h ≠ pathCount label chosen →
      cost w (pathCount label chosen) + 1 ≤ cost w (pathCount label h) := by
  exact AlignmentDetours.coordinate_potentials_imply_margin edge label w s t chosen L hnonneg hbounded hpot

end AlignmentDetoursChallenge
