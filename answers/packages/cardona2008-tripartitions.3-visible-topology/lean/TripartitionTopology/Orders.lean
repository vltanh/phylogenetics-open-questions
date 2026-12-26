module

public import TripartitionTopology.Paths

@[expose] public section

open Finset
open scoped Classical

namespace TripartitionTopology

variable {n : ℕ} {N : Network n}

theorem mem_cluster_iff (u : N.Vertex) (i : Fin n) :
    i ∈ N.cluster u ↔ N.Reaches u (N.label i) := by
  unfold Network.cluster
  exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem mem_strict_cluster_iff (u : N.Vertex) (i : Fin n) :
    i ∈ N.strictCluster u ↔ N.Dominates u (N.label i) := by
  unfold Network.strictCluster
  exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem reaches_cluster_subset {u v : N.Vertex} (h : N.Reaches u v) :
    N.cluster v ⊆ N.cluster u :=
  fun i hi => (mem_cluster_iff u i).mpr (reaches_trans h ((mem_cluster_iff v i).mp hi))

theorem dominates_cluster_subset {u v : N.Vertex} (h : N.Dominates u v) :
    N.strictCluster v ⊆ N.strictCluster u :=
  fun i hi => (mem_strict_cluster_iff u i).mpr (dominates_trans h ((mem_strict_cluster_iff v i).mp hi))

private theorem visible_comparable (hN : N.Valid) {u v : N.Vertex} (hv : N.Visible v)
    (hC : N.cluster v ⊆ N.cluster u) : N.Reaches u v ∨ N.Reaches v u := by
  obtain ⟨i, hi⟩ := hv
  have hd := (mem_strict_cluster_iff v i).mp hi
  have hr := (mem_cluster_iff v i).mpr (dominates_reaches hN hd)
  exact comparable_from_dominated_descendant hN ((mem_cluster_iff u i).mp (hC hr)) hd

private theorem reaches_equal_cluster_dom (hN : N.Valid) {u v : N.Vertex} (hu : N.Visible u)
    (hC : N.cluster v = N.cluster u) (hr : N.Reaches u v) : N.Dominates u v := by
  obtain ⟨i, hi⟩ := hu
  have hd := (mem_strict_cluster_iff u i).mp hi
  have hc := (mem_cluster_iff u i).mpr (dominates_reaches hN hd)
  exact dominates_of_reaches_common_descendant hN hr ((mem_cluster_iff v i).mp (hC ▸ hc)) hd

private theorem comparable_dominates (hN : N.Valid) {u v : N.Vertex} {i : Fin n}
    (hu : i ∈ N.strictCluster u) (hv : i ∈ N.strictCluster v) :
    N.Dominates u v ∨ N.Dominates v u := by
  have hu' := (mem_strict_cluster_iff u i).mp hu
  have hv' := (mem_strict_cluster_iff v i).mp hv
  have hru := dominates_reaches hN hu'
  have hrv := dominates_reaches hN hv'
  rcases comparable_from_dominated_descendant hN hru hv' with h | h
  · exact Or.inl (dominates_of_reaches_common_descendant hN h hrv hu')
  · exact Or.inr (dominates_of_reaches_common_descendant hN h hru hv')

theorem visible_order_formulas {n : ℕ} (N : Network n) (hN : N.Valid)
    (u v : N.Vertex) (hu : N.Visible u) (hv : N.Visible v)
    (hkey : N.profile u ≠ N.profile v) :
    (N.Reaches u v ↔
      N.cluster v ⊂ N.cluster u ∨
        (N.cluster v = N.cluster u ∧ N.strictCluster v ⊂ N.strictCluster u)) ∧
    (N.Dominates u v ↔
      N.strictCluster v ⊂ N.strictCluster u ∨
        (N.strictCluster v = N.strictCluster u ∧ N.cluster v ⊂ N.cluster u)) := by
  constructor
  · constructor
    · intro h
      have hc := reaches_cluster_subset h
      by_cases he : N.cluster v = N.cluster u
      · refine Or.inr ⟨he, Finset.ssubset_iff_subset_ne.mpr ⟨dominates_cluster_subset
          (reaches_equal_cluster_dom hN hu he h), ?_⟩⟩
        exact fun ha => hkey (Prod.ext he.symm ha.symm)
      · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hc, he⟩)
    · rintro (hc | ⟨he, ha⟩)
      · rcases visible_comparable hN hv hc.subset with hr | hr
        · exact hr
        · exact (hc.not_subset (reaches_cluster_subset hr)).elim
      · rcases visible_comparable hN hv he.le with hr | hr
        · exact hr
        · exact (ha.not_subset (dominates_cluster_subset
            (reaches_equal_cluster_dom hN hv he.symm hr))).elim
  · constructor
    · intro h
      have ha := dominates_cluster_subset h
      by_cases he : N.strictCluster v = N.strictCluster u
      · refine Or.inr ⟨he, Finset.ssubset_iff_subset_ne.mpr ⟨reaches_cluster_subset (dominates_reaches hN h), ?_⟩⟩
        exact fun hc => hkey (Prod.ext hc.symm he.symm)
      · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨ha, he⟩)
    · obtain ⟨i, hi⟩ := hv
      rintro (ha | ⟨he, hc⟩)
      · rcases comparable_dominates hN (ha.subset hi) hi with hd | hd
        · exact hd
        · exact (ha.not_subset (dominates_cluster_subset hd)).elim
      · have hi' : i ∈ N.strictCluster u := he ▸ hi
        rcases comparable_dominates hN hi' hi with hd | hd
        · exact hd
        · exact (hc.not_subset (reaches_cluster_subset (dominates_reaches hN hd))).elim

theorem visible_class_convex_chains {n : ℕ} (N : Network n) (hN : N.Valid)
    (u v : N.Vertex) (hu : N.Visible u) (hv : N.Visible v)
    (hkey : N.profile u = N.profile v) :
    (N.Reaches u v ∨ N.Reaches v u) ∧
    (N.Reaches u v ↔ N.Dominates u v) ∧
    ∀ w, N.Visible w → N.Reaches u w → N.Reaches w v →
      N.profile w = N.profile u := by
  have hc : N.cluster v = N.cluster u := (congrArg Prod.fst hkey).symm
  have ha : N.strictCluster v = N.strictCluster u := (congrArg Prod.snd hkey).symm
  refine ⟨visible_comparable hN hv hc.le,
    ⟨reaches_equal_cluster_dom hN hu hc, dominates_reaches hN⟩, ?_⟩
  intro w hw huw hwv
  have hc' : N.cluster w = N.cluster u :=
    Subset.antisymm (reaches_cluster_subset huw) (hc ▸ reaches_cluster_subset hwv)
  have hd := reaches_equal_cluster_dom hN hu hc' huw
  have h'd := reaches_equal_cluster_dom hN hw (hc.trans hc'.symm) hwv
  have hsub : N.strictCluster u ⊆ N.strictCluster w := by
    rw [← ha]
    exact dominates_cluster_subset h'd
  exact Prod.ext hc' (Subset.antisymm (dominates_cluster_subset hd) hsub)

end TripartitionTopology
