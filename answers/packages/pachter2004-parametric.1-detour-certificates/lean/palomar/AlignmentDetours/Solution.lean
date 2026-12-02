import AlignmentDetours.Results

namespace AlignmentDetoursSolution

open AlignmentDetours

/-- Section 1: dropping gap emissions and DD preserves all equality information. -/
theorem projection_preserves_summary_equality {ell : ℕ} (x y : List (Fin ell))
    (p q : List Vertex)
    (hp : AlignmentPath (alignmentArc x.length y.length) .source .sink p)
    (hq : AlignmentPath (alignmentArc x.length y.length) .source .sink q) :
    pathCount (retainedLabel x y) p = pathCount (retainedLabel x y) q ↔
      pathCount (fullLabel x y) p = pathCount (fullLabel x y) q := by
  exact AlignmentDetours.projection_preserves_summary_equality x y p q hp hq

/-- Theorem 1: local detours suffice and admit bounded integer certificates. -/
theorem realizable_iff_no_balanced_detours {O J V : Type} [Fintype O] [Fintype J]
    (edge : O → V → V → Prop) (label : O → V → V → Summary J)
    (source sink : V) (chosen : O → List V) (rank : O → V → ℕ)
    (L : ℕ) (hL : 1 ≤ L)
    (hdag : ∀ z u v, edge z u v → rank z u < rank z v)
    (hfinite : ∀ z, {h | AlignmentPath (edge z) source sink h}.Finite)
    (hchosen : ∀ z, AlignmentPath (edge z) source sink (chosen z))
    (hbound : ∀ z delta, DetourDifference (edge z) (label z) (chosen z) delta →
      ∀ j, (delta j).natAbs ≤ L) :
    Realizable edge label source sink chosen ↔
      ¬ Balanced {delta | ∃ z, DetourDifference (edge z) (label z) (chosen z) delta} L := by
  exact AlignmentDetours.realizable_iff_no_balanced_detours edge label source sink chosen rank L hL hdag hfinite hchosen hbound

/-- Theorem 1 specialized to the source's pair-HMM graph, with L = max(1,n+m). -/
theorem pair_hmm_detour_certificate (ell n m : ℕ)
    (chosen : ((Fin n → Fin ell) × (Fin m → Fin ell)) → List Vertex)
    (hchosen : ∀ z, AlignmentPath (alignmentArc n m) .source .sink (chosen z)) :
    let O := (Fin n → Fin ell) × (Fin m → Fin ell)
    let edge : O → Vertex → Vertex → Prop := fun _ => alignmentArc n m
    let label : O → Vertex → Vertex → Summary (Coord ell) :=
      fun z => retainedLabel (List.ofFn z.1) (List.ofFn z.2)
    Realizable edge label .source .sink chosen ↔
      ¬ Balanced {delta | ∃ z, DetourDifference (edge z) (label z) (chosen z) delta}
        (max 1 (n + m)) := by
  exact AlignmentDetours.pair_hmm_detour_certificate ell n m chosen hchosen

/-- Theorem 2: two distinct best vectors per predecessor suffice under translation. -/
theorem two_best_survive_translation {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]
    (w : J → ℝ) (A : I → Set (Summary J)) (delta : I → Summary J)
    (hfinite : ∀ i, (A i).Finite) (v : Summary J) :
    AmongTwo w (TranslatedUnion A delta) v ↔
    AmongTwo w (TranslatedUnion (fun i => {u | AmongTwo w (A i) u}) delta) v := by
  exact AlignmentDetours.two_best_survive_translation w A delta hfinite v

/-- Theorem 2: coordinate-indexed arc potentials characterize the competitor margin. -/
theorem margin_iff_coordinate_potentials {J V : Type} [Fintype J] [Fintype V]
    (edge : V → V → Prop) (label : V → V → Summary J) (w : J → ℝ)
    (source sink : V) (chosen : List V) (L : ℕ) (rank : V → ℕ)
    (hchosen : AlignmentPath edge source sink chosen)
    (hrank : ∀ u v, edge u v → rank u < rank v)
    (hnonneg : ∀ u v j, edge u v → 0 ≤ label u v j)
    (hbounded : ∀ h v j, AlignmentPath edge source v h → pathCount label h j ≤ (L : ℤ)) :
    (∀ h, AlignmentPath edge source sink h → pathCount label h ≠ pathCount label chosen →
      cost w (pathCount label chosen) + 1 ≤ cost w (pathCount label h)) ↔
    (∀ j, ∃ p : V × ℕ → ℝ, p (source, 0) = 0 ∧
      (∀ u v, Relation.ReflTransGen (coordinateArc edge label j L) (source, 0) u →
        coordinateArc edge label j L u v → p v ≤ p u + cost w (liftedLabel label u v)) ∧
      (∀ k, Relation.ReflTransGen (coordinateArc edge label j L) (source, 0) (sink, k) →
        (k : ℤ) ≠ pathCount label chosen j →
        cost w (pathCount label chosen) + 1 ≤ p (sink, k))) := by
  exact AlignmentDetours.margin_iff_coordinate_potentials edge label w source sink chosen L rank hchosen hrank hnonneg hbounded

/-- Theorem 3: allow fan-boundary ties and compare paths using a fixed move order. -/
theorem lexicographic_detour_certificate (ell n m : ℕ) (order : Move → Fin 3)
    (horder : Function.Injective order)
    (chosen : ((Fin n → Fin ell) × (Fin m → Fin ell)) → List Vertex)
    (hchosen : ∀ z, AlignmentPath (alignmentArc n m) .source .sink (chosen z)) :
    let O := (Fin n → Fin ell) × (Fin m → Fin ell)
    let edge := alignmentArc n m
    let label : O → Vertex → Vertex → Summary (Coord ell) :=
      fun z => retainedLabel (List.ofFn z.1) (List.ofFn z.2)
    (∃ w : Coord ell → ℝ, ∀ z h, AlignmentPath edge .source .sink h →
      let change := cost w (pathCount (label z) h - pathCount (label z) (chosen z))
      0 ≤ change ∧ (earlier order h (chosen z) → 0 < change)) ↔
    ¬ MarkedBalanced {row | ∃ z, MarkedDifference edge (label z) order (chosen z) row}
      (max 1 (n + m)) := by
  exact AlignmentDetours.lexicographic_detour_certificate ell n m order horder chosen hchosen

end AlignmentDetoursSolution
