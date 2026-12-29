module

public import Regularization.Readout

public noncomputable section

namespace Regularization

open Finset
variable {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]

omit [DecidableEq Leaf] in
theorem cluster_tip (G : DAG Leaf) (x : Leaf) : G.cluster (G.tip x) = {x} := by
  ext y
  rw [mem_cluster, mem_singleton]
  exact ⟨fun h => G.labels (G.sink _ _ h), fun h => h ▸ le_rfl⟩

private def entry (G : DAG Leaf) : Locus Leaf → Option (Finset Leaf)
  | .inl x => some {x}
  | .inr p => G.table p

private theorem entry_spec (G : DAG Leaf) (p : Locus Leaf) (a : Finset Leaf) :
    entry G p = some a ↔ ∃ v, G.IsLCA (locusSet p) v ∧ G.cluster v = a := by
  cases p with
  | inr q => exact row_spec _ _ _
  | inl x =>
    constructor
    · intro h
      exact ⟨_, tip_is_lca G x, (cluster_tip G x).trans (Option.some.inj h)⟩
    · rintro ⟨v,hv,rfl⟩
      rw [IsLeast.unique hv (tip_is_lca G x), cluster_tip]
      rfl

private theorem full_iff (G : DAG Leaf) (p q : Locus Leaf) :
    G.full p q ↔ ∃ a b, entry G p = some a ∧ entry G q = some b ∧ locusSet p ⊆ b := by
  constructor
  · rintro ⟨v,w,hv,hw,h⟩
    exact ⟨_,_,(entry_spec G p _).mpr ⟨_,hv,rfl⟩,
      (entry_spec G q _).mpr ⟨_,hw,rfl⟩,(lca_lower_iff G hv).mp h⟩
  · rintro ⟨a,b,hp,hq,h⟩
    obtain ⟨v,hv,rfl⟩ := (entry_spec G p _).mp hp
    obtain ⟨w,hw,rfl⟩ := (entry_spec G q _).mp hq
    exact ⟨v,w,hv,hw,(lca_lower_iff G hv).mpr h⟩

private theorem entry_same {G H : DAG Leaf} (e : G.full = H.full)
    (p : PairMask Leaf) (a : Finset Leaf) (h : G.table p = some a) :
    H.table p = some a := by
  obtain ⟨v,hv,rfl⟩ := (row_spec G p _).mp h
  have hh : H.full (.inr p) (.inr p) := e ▸
    (show G.full (.inr p) (.inr p) from ⟨v,v,hv,hv,le_rfl⟩)
  obtain ⟨w,_,hw,_,_⟩ := hh
  apply (row_spec H p _).mpr
  refine ⟨w,hw,?_⟩
  have key (J : DAG Leaf) (y : J.Vertex) (hy : J.IsLCA p.val y) (x : Leaf) :
      x ∈ J.cluster y ↔ J.full (.inl x) (.inr p) := by
    rw [mem_cluster]
    constructor
    · exact fun hxy => ⟨_,_,tip_is_lca J x,hy,hxy⟩
    · rintro ⟨a,b,ha,hb,hab⟩
      rwa [IsLeast.unique ha (tip_is_lca J x), IsLeast.unique hb hy] at hab
  ext x
  rw [key H w hw x, key G v hv x, e]

theorem full_iff_table (G H : DAG Leaf) : G.full = H.full ↔ G.table = H.table := by
  constructor
  · intro h
    funext p
    cases hg : G.table p with
    | some a => exact (entry_same h p a hg).symm
    | none =>
      cases hh : H.table p with
      | none => rfl
      | some a => exact hg.symm.trans (entry_same h.symm p a hh)
  · intro h
    have he : entry G = entry H := by
      funext p
      cases p with
      | inl x => rfl
      | inr q => exact congrFun h q
    funext p q
    apply propext
    rw [full_iff,full_iff,he]

private abbrev Retained (G : DAG Leaf) := {v // G.relevant v}

private theorem cluster_representation (G : DAG Leaf) (a : Finset Leaf) :
    a ∈ ClusterFamily G.table ↔ ∃ v : Retained G, G.cluster v.val = a := by
  constructor
  · rintro (⟨x,rfl⟩ | ⟨p,h⟩)
    · exact ⟨⟨G.tip x,.inl x,tip_is_lca G x⟩,cluster_tip G x⟩
    · obtain ⟨v,hv,rfl⟩ := (row_spec G p a).mp h
      exact ⟨⟨v,.inr p,hv⟩,rfl⟩
  · rintro ⟨⟨v,p,hv⟩,rfl⟩
    cases p with
    | inl x =>
      left
      refine ⟨x,?_⟩
      change G.cluster v = {x}
      rw [IsLeast.unique hv (tip_is_lca G x),cluster_tip]
    | inr p => exact Or.inr ⟨p,(row_spec G _ _).mpr ⟨v,hv,rfl⟩⟩

private theorem retained_order (G : DAG Leaf) (v w : Retained G) :
    G.cluster v.val ⊆ G.cluster w.val ↔ v ≤ w := by
  obtain ⟨p,hp⟩ := v.property
  exact ⟨fun hs => (lca_lower_iff G hp).mpr
    (((lca_lower_iff G hp).mp le_rfl).trans hs), cluster_mono G⟩

private def clusterIso (G : DAG Leaf) : Retained G ≃o ↥(ClusterFamily G.table) := by
  let f : Retained G → ↥(ClusterFamily G.table) := fun v =>
    ⟨G.cluster v.val, (cluster_representation G _).mpr ⟨v,rfl⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · intro v w e
      have h : G.cluster v.val = G.cluster w.val := congrArg Subtype.val e
      exact le_antisymm ((retained_order G v w).mp (le_of_eq h))
        ((retained_order G w v).mp (ge_of_eq h))
    · rintro ⟨a,ha⟩
      obtain ⟨v,hv⟩ := (cluster_representation G a).mp ha
      exact ⟨v,Subtype.ext hv⟩
  exact { toEquiv := Equiv.ofBijective f hb, map_rel_iff' := retained_order G _ _ }

theorem retained_isomorphism (G H : DAG Leaf) :
    G.regIso H ↔ ClusterFamily G.table = ClusterFamily H.table := by
  constructor
  · rintro ⟨f,hf⟩
    have preserves (v : Retained G) : G.cluster v.val = H.cluster (f v).val := by
      ext x
      let u : Retained G := ⟨G.tip x,.inl x,tip_is_lca G x⟩
      rw [mem_cluster,mem_cluster,← hf u x rfl]
      exact (f.le_iff_le (x := u) (y := v)).symm
    ext a
    rw [cluster_representation,cluster_representation]
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨f v,(preserves v).symm⟩
    · rintro ⟨w,rfl⟩
      exact ⟨f.symm w,by rw [preserves, f.apply_symm_apply]⟩
  · intro h
    let congr := Set.orderIsoOfEq _ _ h
    let f := ((clusterIso G).trans congr).trans (clusterIso H).symm
    refine ⟨f,?_⟩
    intro v x hx
    let w : Retained H := ⟨H.tip x,.inl x,tip_is_lca H x⟩
    suffices f v = w by exact congrArg Subtype.val this
    apply (clusterIso H).injective
    change (clusterIso H) ((clusterIso H).symm (congr (clusterIso G v))) = clusterIso H w
    rw [OrderIso.apply_symm_apply]
    apply Subtype.ext
    change G.cluster v.val = H.cluster (H.tip x)
    rw [hx,cluster_tip,cluster_tip]

end Regularization
