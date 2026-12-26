module

public import BipartitionLift.Model

@[expose] public section

namespace BipartitionLift

open Finset
open scoped Classical

theorem isomorphic_refl {n : ℕ} (G : Network n) : Isomorphic G G := by
  sorry

theorem reverse_isomorphism {n : ℕ} {G H : Network n} {f : G.Vertex ≃ H.Vertex}
    (hm : KeepsMarks G H f) (ha : PreservesArcs G H f) :
    KeepsMarks H G f.symm ∧ PreservesArcs H G f.symm := by
  sorry

theorem isomorphic_symm {n : ℕ} {G H : Network n} (h : Isomorphic G H) :
    Isomorphic H G := by
  sorry

theorem isomorphic_trans {n : ℕ} {G H K : Network n} (h : Isomorphic G H)
    (k : Isomorphic H K) : Isomorphic G K := by
  sorry

theorem map_path {n : ℕ} {G H : Network n} {f : G.Vertex ≃ H.Vertex}
    (ha : PreservesArcs G H f) {u v : G.Vertex} {p : List G.Vertex} (hp : G.path u v p) :
    H.path (f u) (f v) (p.map f) := by
  sorry

theorem cluster_preserved {n : ℕ} {G H : Network n} {f : G.Vertex ≃ H.Vertex}
    (hm : KeepsMarks G H f) (ha : PreservesArcs G H f) (v : G.Vertex) :
    G.cluster v = H.cluster (f v) := by
  sorry

theorem strict_cluster_preserved {n : ℕ} {G H : Network n} {f : G.Vertex ≃ H.Vertex}
    (hm : KeepsMarks G H f) (ha : PreservesArcs G H f) (v : G.Vertex) :
    G.strictCluster v = H.strictCluster (f v) := by
  sorry

theorem bipartitions_preserved {n : ℕ} {G H : Network n} (h : Isomorphic G H) :
    G.bipartitions = H.bipartitions := by
  sorry

theorem indegree_preserved {n : ℕ} {G H : Network n} {f : G.Vertex ≃ H.Vertex}
    (ha : PreservesArcs G H f) (v : G.Vertex) : G.inDegree v = H.inDegree (f v) := by
  sorry

theorem cluster_multiplicity_preserved {n : ℕ} {G H : Network n} (h : Isomorphic G H)
    (C : Finset (Fin n)) : G.clusterMultiplicity C = H.clusterMultiplicity C := by
  sorry

theorem distance_preserves_positive {n : ℕ} (G H : Network n)
    (h : 0 < bipartitionDistance G H) : distance G H = bipartitionDistance G H := by
  sorry

theorem distance_agrees_on_separating_class {n : ℕ} {S : Set (Network n)}
    (hs : ∀ G ∈ S, ∀ H ∈ S, G.bipartitions = H.bipartitions → Isomorphic G H)
    {G H : Network n} (hg : G ∈ S) (hh : H ∈ S) : distance G H = bipartitionDistance G H := by
  sorry

theorem least_integer_metric_majorant (n : ℕ) :
    NetworkMetric (distance (n := n)) ∧
    (∀ G H : Network n, G.Valid → H.Valid → 0 < bipartitionDistance G H →
      distance G H = bipartitionDistance G H) ∧
    (∀ d : Network n → Network n → ℕ, NetworkMetric d →
      (∀ G H, G.Valid → H.Valid → bipartitionDistance G H ≤ d G H) →
      ∀ G H, G.Valid → H.Valid → distance G H ≤ d G H) := by
  sorry

theorem multiplicity_lift_metric (n : ℕ) :
    NetworkMetric (multiplicityLift (n := n)) ∧
    (∀ G H : Network n, G.Valid → H.Valid → 0 < bipartitionDistance G H →
      multiplicityLift G H = bipartitionDistance G H) := by
  sorry

theorem lift_metric_iff_fibre_bounds {α β : Type} (map : α → β)
    (base : β → β → ℝ) (within : α → α → ℝ)
    (hbase : RealMetric β base) (hwithin : FibreMetric map within) :
    RealMetric α (glued map base within) ↔
      ∀ x y z, map x = map y → map x ≠ map z →
        within x y ≤ 2 * base (map x) (map z) := by
  sorry

theorem visible_order_preserved {n : ℕ} {G H : Network n} (hG : G.Valid)
    {f : G.Vertex ≃ H.Vertex} (ha : PreservesArcs G H f)
    {rG : G.Vertex → ℕ} {rH : H.Vertex → ℕ}
    (hrG : TopologicalOrder G rG) (hrH : TopologicalOrder H rH)
    {u v : G.Vertex} (hs : G.strictCluster u = G.strictCluster v)
    (hv : (G.strictCluster v).Nonempty) :
    rG u < rG v ↔ rH (f u) < rH (f v) := by
  sorry

theorem isomorphism_iff_anchored_candidate {n : ℕ} (G H : Network n)
    (hG : G.Valid) (_hH : H.Valid) (rG : G.Vertex → ℕ) (rH : H.Vertex → ℕ)
    (hrG : TopologicalOrder G rG) (hrH : TopologicalOrder H rH) :
    Isomorphic G H ↔ ∃ f : G.Vertex ≃ H.Vertex,
      RespectsAlignment G H rG rH f ∧ KeepsMarks G H f ∧ PreservesArcs G H f := by
  sorry

end BipartitionLift
