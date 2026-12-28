module

public import BipartitionLift.Model

@[expose] public section

open Finset
open scoped Classical

namespace BipartitionLift

theorem isomorphic_refl {n : ℕ} (G : Network n) : Isomorphic G G := by
  exact ⟨Equiv.refl G.Vertex, ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

theorem reverse_isomorphism {n : ℕ} {G H : Network n} {f : G.Vertex ≃ H.Vertex}
    (hm : KeepsMarks G H f) (ha : PreservesArcs G H f) :
    KeepsMarks H G f.symm ∧ PreservesArcs H G f.symm := by
  refine ⟨⟨?_, fun i => ?_⟩, fun a b => ?_⟩
  · simpa only [Equiv.symm_apply_apply] using (congrArg f.symm hm.1).symm
  · simpa only [Equiv.symm_apply_apply] using (congrArg f.symm (hm.2 i)).symm
  · simpa only [Equiv.apply_symm_apply] using (ha (f.symm a) (f.symm b)).symm

theorem isomorphic_symm {n : ℕ} {G H : Network n} (h : Isomorphic G H) :
    Isomorphic H G := by
  obtain ⟨f, hm, ha⟩ := h
  exact ⟨f.symm, reverse_isomorphism hm ha⟩

theorem isomorphic_trans {n : ℕ} {G H K : Network n} (h : Isomorphic G H)
    (k : Isomorphic H K) : Isomorphic G K := by
  obtain ⟨f, hf, ha⟩ := h
  obtain ⟨g, hg, hb⟩ := k
  exact ⟨f.trans g, ⟨(congrArg g hf.1).trans hg.1, fun i => (congrArg g (hf.2 i)).trans (hg.2 i)⟩,
    fun x y => (ha x y).trans (hb (f x) (f y))⟩

theorem map_path {n : ℕ} {G H : Network n} {f : G.Vertex ≃ H.Vertex}
    (ha : PreservesArcs G H f) {u v : G.Vertex} {p : List G.Vertex} (hp : G.path u v p) :
    H.path (f u) (f v) (p.map f) := by
  refine ⟨by simp [hp.1], by simp [hp.2.1], ?_⟩
  rw [List.isChain_map]
  exact hp.2.2.imp (fun a b h => (ha a b).symm.trans h)

private theorem mem_cluster_iff {n : ℕ} (G : Network n) (v : G.Vertex) (i : Fin n) :
    i ∈ G.cluster v ↔ G.reaches v (G.label i) := by
  unfold Network.cluster
  exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem cluster_preserved {n : ℕ} {G H : Network n} {f : G.Vertex ≃ H.Vertex}
    (hm : KeepsMarks G H f) (ha : PreservesArcs G H f) (v : G.Vertex) :
    G.cluster v = H.cluster (f v) := by
  apply Finset.ext
  intro i
  rw [mem_cluster_iff, mem_cluster_iff]
  unfold Network.reaches
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.map f, hm.2 i ▸ map_path ha hp⟩
  · rintro ⟨p, hp⟩
    have hh := map_path (reverse_isomorphism hm ha).2 hp
    exact ⟨p.map f.symm, by simpa only [Equiv.symm_apply_apply,
      (reverse_isomorphism hm ha).1.2 i] using hh⟩

theorem strict_cluster_preserved {n : ℕ} {G H : Network n} {f : G.Vertex ≃ H.Vertex}
    (hm : KeepsMarks G H f) (ha : PreservesArcs G H f) (v : G.Vertex) :
    G.strictCluster v = H.strictCluster (f v) := by
  have htransport {N M : Network n} {g : N.Vertex ≃ M.Vertex} (hmarks : KeepsMarks N M g)
      (harcs : PreservesArcs N M g) (u : N.Vertex) (i : Fin n)
      (hdom : N.dominates u (N.label i)) : M.dominates (g u) (M.label i) := by
    intro p hp
    obtain ⟨hinv, ha'⟩ := reverse_isomorphism hmarks harcs
    have hh : N.path N.root (N.label i) (p.map g.symm) := by
      simpa only [hinv.1, hinv.2 i] using map_path ha' hp
    obtain ⟨u', hmem, he⟩ := List.mem_map.mp (hdom _ hh)
    exact (g.symm_apply_eq.mp he) ▸ hmem
  apply Finset.ext
  intro i
  simp only [Network.strictCluster, mem_filter, mem_univ, true_and]
  constructor
  · exact htransport hm ha v i
  · intro h
    obtain ⟨hmi, hai⟩ := reverse_isomorphism hm ha
    simpa only [Equiv.symm_apply_apply] using htransport hmi hai (f v) i h

theorem bipartitions_preserved {n : ℕ} {G H : Network n} (h : Isomorphic G H) :
    G.bipartitions = H.bipartitions := by
  have hsub {N M : Network n} (h : Isomorphic N M) : N.bipartitions ⊆ M.bipartitions := by
    obtain ⟨f, hm, ha⟩ := h
    intro C hC
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hC
    obtain ⟨u, hu⟩ := (mem_filter.mp hv).2
    exact mem_image.mpr ⟨f v, mem_filter.mpr ⟨@mem_univ M.Vertex M.finite (f v), f u, (ha u v).symm.trans hu⟩,
      (cluster_preserved hm ha v).symm⟩
  exact Subset.antisymm (hsub h) (hsub (isomorphic_symm h))

theorem indegree_preserved {n : ℕ} {G H : Network n} {f : G.Vertex ≃ H.Vertex}
    (ha : PreservesArcs G H f) (v : G.Vertex) : G.inDegree v = H.inDegree (f v) := by
  unfold Network.inDegree
  rw [← card_map (f := f.toEmbedding)]
  apply congrArg Finset.card
  ext w
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact (ha u v).symm.trans hu
  · intro hw
    refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
    rw [ha, Equiv.apply_symm_apply]
    exact hw

theorem cluster_multiplicity_preserved {n : ℕ} {G H : Network n} (h : Isomorphic G H)
    (C : Finset (Fin n)) : G.clusterMultiplicity C = H.clusterMultiplicity C := by
  obtain ⟨f, hm, ha⟩ := h
  unfold Network.clusterMultiplicity
  have hmap : (@univ G.Vertex G.finite).map f.toEmbedding = @univ H.Vertex H.finite := by
    ext w
    simp only [mem_map, mem_univ, true_and, iff_true]
    exact ⟨f.symm w, f.apply_symm_apply w⟩
  rw [← hmap, sum_map]
  exact sum_congr rfl (fun v _ => by
    simp only [Equiv.toEmbedding_apply, ← cluster_preserved hm ha v, ← indegree_preserved ha v])

end BipartitionLift
