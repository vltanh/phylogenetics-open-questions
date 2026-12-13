import ABruijnQuotient.Challenge

namespace ABruijnQuotientChallenge

open ABruijnQuotient
open scoped BigOperators

theorem run_maps_whole_tiles (r : Run) (cuts : Set ℕ)
    (ends : r.HasEndpoints cuts) (closed : r.ClosedCuts cuts)
    (u v : ℕ) (tile : IsTile cuts u v) (left : r.a ≤ u) (right : v ≤ r.a+r.length) :
    IsTile cuts (min (r.cutImage u) (r.cutImage v)) (max (r.cutImage u) (r.cutImage v)) ∧
    max (r.cutImage u) (r.cutImage v) - min (r.cutImage u) (r.cutImage v) = v-u := by
  sorry

theorem signed_component_quotient {d : ℕ} (length : Fin d → ℕ)
    (edges : Fin d → Fin d → Bool → Prop) (valid : SignedSystem length edges)
    (frame : Frame d) (hf : frame.Valid edges) (p q : TilePoint length) :
    tileRel edges p q ↔ tileLabel frame p = tileLabel frame q := by
  sorry

theorem mirrored_component_count (length : ℕ) :
    (foldedOffsets length).card = (length+1)/2 := by
  sorry

theorem quotient_occurrence_labels {N d : ℕ} (length : Fin d → ℕ)
    (edges : Fin N → Fin N → Prop) (signed : Fin d → Fin d → Bool → Prop)
    (valid : SignedSystem length signed) (frame : Frame d) (hf : frame.Valid signed)
    (start : Fin d → ℕ) (locate : Fin N ≃ TilePoint length)
    (coordinates : ∀ x, x.val = start (locate x).tile + (locate x).offset)
    (ordered : ∀ i j, i < j → start i + length i ≤ start j)
    (matching : ∀ x y, SameComponent edges x y ↔ tileRel signed (locate x) (locate y))
    (occurrences : List (EdgeOccurrence (Fin N))) :
    occurrences.map (EdgeOccurrence.relabel (rawTileLabel start locate frame)) =
      occurrences.map (EdgeOccurrence.relabel (orbitLabel edges)) := by
  sorry

theorem full_span_shifts {N : ℕ} (periods : Finset ℕ) (nonempty : periods.Nonempty)
    (h : ∀ step ∈ periods, 0 < step ∧ 2*step ≤ N) (x y : Fin N) :
    SameComponent (shiftEdge periods) x y ↔
      x.val % periods.gcd id = y.val % periods.gcd id := by
  sorry

theorem count_after_singleton_pair {N : ℕ} (edges : Fin N → Fin N → Prop)
    (x y : Fin N) :
    orbitCount (joinPair edges x y) + (if orbitLabel edges x = orbitLabel edges y then 0 else 1)
      = orbitCount edges := by
  sorry

theorem collapsed_prefix_detects_hit {N : ℕ} (edges : Fin N → Fin N → Prop)
    (p : ℕ) (positive : 0 < p) (x first : Fin N) (hfirst : first.val = 0) :
    SameComponent (collapsePrefix edges p) x first ↔
      ∃ y : Fin N, SameComponent edges x y ∧ y.val < p := by
  sorry

theorem marked_orbit_weight {N : ℕ} (edges : Fin N → Fin N → Prop)
    (x seed : Fin N) (p : ℕ) :
    (∑ y : Fin N, if orbitLabel edges y = orbitLabel edges seed
         then (pointWeight x p y).1 else 0) =
       (if orbitLabel edges x = orbitLabel edges seed then 1 else 0) ∧
    (∑ y : Fin N, if orbitLabel edges y = orbitLabel edges seed
         then (pointWeight x p y).2 else 0) = prefixRank edges seed p := by
  sorry

theorem rank_select_recovers_occurrences {N : ℕ} (edges : Fin N → Fin N → Prop)
    (x y : Fin N) :
    SameComponent edges x y ↔ prefixRank edges x y.val < prefixRank edges x (y.val+1) := by
  sorry

end ABruijnQuotientChallenge
