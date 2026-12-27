module

public import CoupledClusters.Common

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

lemma row_subset_maximal {P : Profile} {t : Row} (ht : t ∈ P.rows) :
    ∃ u ∈ maximalRows P, t ⊆ u := by
  classical
  let eligible := P.rows.filter (fun u => t ⊆ u)
  obtain ⟨u, hu, largest⟩ := Finset.exists_max_image eligible Finset.card
    ⟨t, mem_filter.mpr ⟨ht, Subset.rfl⟩⟩
  obtain ⟨huP, htu⟩ := mem_filter.mp hu
  refine ⟨u, mem_filter.mpr ⟨huP, ?_⟩, htu⟩
  rintro ⟨w, hw, hstrict⟩
  have le := largest w (mem_filter.mpr ⟨hw, htu.trans hstrict.subset⟩)
  exact (card_lt_card hstrict).not_ge le

lemma monotone_display {N : Graph} {X : Finset ℕ} {t u : Row} (h : t ⊆ u)
    (hu : Displays N X u) : Displays N X t := by
  obtain ⟨A, switch, cover⟩ := hu
  exact ⟨A, switch, h.trans cover⟩

/-- `lem:dom` Deletion of dominated inputs preserves feasibility. -/
theorem Proof.domination {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ Feasible { P with rows := maximalRows P } k := by
  have _ := hp.1
  constructor
  · rintro ⟨N, hN, hK, display⟩
    exact ⟨N, hN, hK, fun t ht => display t (mem_filter.mp ht).1⟩
  · rintro ⟨N, hN, hK, display⟩
    refine ⟨N, hN, hK, fun t ht => ?_⟩
    obtain ⟨u, hu, hsub⟩ := row_subset_maximal ht
    exact monotone_display hsub (display u hu)

/-- `lem:relax` Every feasible profile passes the single-cluster test. -/
theorem Proof.cluster_relaxation {P : Profile} {k : ℕ} (hp : good P) (h : Feasible P k) :
    SeparatelyFeasible P k := by
  have _ := hp.1
  obtain ⟨N, hN, hK, display⟩ := h
  refine ⟨N, hN, hK, fun C hC => ?_⟩
  obtain ⟨t, ht, hCt⟩ := mem_biUnion.mp hC
  exact monotone_display (singleton_subset_iff.mpr hCt) (display t (mem_filter.mp ht).1)

/-- `lem:add` Adding all requirement vertices preserves a width bound. -/
theorem Proof.width_add_requirements {verts special : Finset V} {arcs added : Finset Arc} {w : ℕ}
    (decomp : WidthAtMost verts arcs w)
    (ends : ∀ e ∈ added, e.1 ∈ special ∧ e.2 ∈ verts) :
    WidthAtMost (verts ∪ special) (arcs ∪ added) (w + special.card) := by
  obtain ⟨B, hCount, hOrder, hBags, hVertices, hEdges, hTree⟩ := decomp
  refine ⟨{B with bag := fun i => B.bag i ∪ special}, hCount, hOrder, ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨union_subset_union (hBags i hi).1 Subset.rfl, ?_⟩
    have hsize := (hBags i hi).2
    exact (card_union_le _ _).trans (by omega)
  · intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨i, hi, hb⟩ := hVertices v hv
      exact ⟨i, hi, mem_union_left _ hb⟩
    · exact ⟨0, hCount, mem_union_right _ hv⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨i, hi, ha, hb⟩ := hEdges e he
      exact ⟨i, hi, mem_union_left _ ha, mem_union_left _ hb⟩
    · obtain ⟨i, hi, hb⟩ := hVertices _ (ends e he).2
      exact ⟨i, hi, mem_union_right _ (ends e he).1, mem_union_left _ hb⟩
  · intro i hi j hj v hv
    by_cases hs : v ∈ special
    · exact mem_union_right _ hs
    · obtain ⟨ha, hb⟩ := mem_inter.mp hv
      exact mem_union_left _ (hTree i hi j hj (mem_inter.mpr
        ⟨(mem_union.mp ha).resolve_right hs, (mem_union.mp hb).resolve_right hs⟩))

end
end CoupledClustersChallenge
