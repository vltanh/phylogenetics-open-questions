module

public import MuAlignment.Padded
public import MuAlignment.Iso

@[expose] public section

open MuAlignment

namespace MuAlignmentChallenge

variable {n k : ℕ}

theorem paddedCost_triangle (gap : ℕ) (a b c : Option (Fin n → ℕ)) :
    paddedCost gap a c ≤ paddedCost gap a b + paddedCost gap b c := by
  exact MuAlignment.paddedCost_triangle gap a b c

theorem paddedDistance_triangle (gap : ℕ) (a b c : Fin k → Option (Fin n → ℕ)) :
    paddedDistance gap a c ≤ paddedDistance gap a b + paddedDistance gap b c := by
  exact MuAlignment.paddedDistance_triangle gap a b c

theorem distance_symm (G H : Network n) (gap : ℕ) :
    distance gap G H = distance gap H G := by
  exact MuAlignment.distance_symm G H gap

theorem optimal_without_saturated_pairs (G H : Network n) (gap : ℕ)
    (h : Nonempty (Matching G H)) :
    ∃ matching : Matching G H, weight gap G H matching = distance gap G H ∧
      ∀ u v, (u, v) ∈ matching.val → u ≠ G.root → (∀ i, u ≠ G.leaf i) →
        cappedCost gap (G.mu u) (H.mu v) < 2 * gap := by
  exact MuAlignment.optimal_without_saturated_pairs G H gap h

theorem zero_weight_same_mu (G H : Network n) (gap : ℕ) (hg : 0 < gap)
    (matching : Matching G H) (hw : weight gap G H matching = 0) :
    G.muMultiplicity = H.muMultiplicity := by
  exact MuAlignment.zero_weight_same_mu G H gap hg matching hw

theorem mu_preserved_by_iso (G H : Network n) (f : G.Vertex ≃ H.Vertex) (hf : ArcIso G H f)
    (u : G.Vertex) : G.mu u = H.mu (f u) := by
  exact MuAlignment.mu_preserved_by_iso G H f hf u

theorem isomorphic_implies_zero_distance (G H : Network n) (gap : ℕ) (hg : 0 < gap)
    (hiso : Isomorphic G H) : distance gap G H = 0 := by
  exact MuAlignment.isomorphic_implies_zero_distance G H gap hg hiso

theorem zero_optimum_has_iso (G H : Network n) (gap : ℕ) (hg : 0 < gap)
    (available : Nonempty (Matching G H))
    (source_separation : G.muMultiplicity = H.muMultiplicity → Isomorphic G H)
    (zero : distance gap G H = 0) :
    ∃ matching : Matching G H, weight gap G H matching = 0 ∧
      ∃ f : G.Vertex ≃ H.Vertex, ArcIso G H f ∧
        ∀ u v, (u, v) ∈ matching.val ↔ f u = v := by
  exact MuAlignment.zero_optimum_has_iso G H gap hg available source_separation zero

theorem matching_has_lossless_overlay (G H : Network n) (matching : Matching G H) :
    ∃ (Position : Type) (left : G.Vertex ↪ Position) (right : H.Vertex ↪ Position)
      (vertexFlags : Position → Bool × Bool) (flags : Position → Position → Bool × Bool),
      (∀ u v, left u = right v ↔ (u, v) ∈ matching.val) ∧
      (∀ i, left (G.leaf i) = right (H.leaf i)) ∧
      (∀ p, (vertexFlags p).1 = true ↔ ∃ u, left u = p) ∧
      (∀ p, (vertexFlags p).2 = true ↔ ∃ v, right v = p) ∧
      (∀ u v, (flags (left u) (left v)).1 = G.arc u v) ∧
      (∀ u v, (flags (right u) (right v)).2 = H.arc u v) := by
  exact MuAlignment.matching_has_lossless_overlay G H matching

end MuAlignmentChallenge
