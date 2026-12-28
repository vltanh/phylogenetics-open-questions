module

public import TripartitionFibres.ChainWeight
public import TripartitionFibres.Skeleton

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
open Network
variable {n : ℕ} {G H : Network n}

theorem Aligned.weight_le {e : G.Vertex ≃ H.Vertex} (a : Aligned G H e)
    (x y : G.Vertex) : G.weight x y ≤ H.weight (e x) (e y) :=
  weight_map e (fun _ _ _ _ eq => e.injective eq) (fun x h => a.inD x ▸ h)
    (fun _ _ => (a.reach _ _).mp) (fun _ _ => (a.reach _ _).mp) (fun _ _ _ _ => (a.reach _ _).mp)

theorem Aligned.detail {e : G.Vertex ≃ H.Vertex} (a : Aligned G H e)
    (flag : Bool) (x) : G.detail flag x = H.detail flag (e x) := by
  unfold Network.detail
  rw [a.prof]
  congr 1
  funext i
  have h₁ := a.weight_le x (G.leaf i)
  have h₂ := a.symm.weight_le (e x) (e (G.leaf i))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h₂
  rw [h₁.antisymm h₂,a.leaf]

theorem weighted_multisets {n : ℕ} (G H : Network n) (h : G.treeChildBinary)
    (t : H.treeChildBinary) (flag : Bool) :
    G.detailMultiplicity flag = H.detailMultiplicity flag ↔
    G.multiplicity = H.multiplicity := by
  refine ⟨forget_mult,fun e => ?_⟩
  obtain ⟨f,hf⟩ := align h t e
  funext key
  apply Fintype.sum_equiv f
  intro x
  rw [hf.detail,hf.inD]

theorem retic_ordinary_copy (h : G.treeChildBinary) {v : G.Vertex} (hv : v ∈ G.retics) :
    ∃ x, G.inDegree x = 1 ∧ G.profile x = G.profile v := by
  have hd : G.outDegree v = 1 := by
    have := deg h v
    have := mem_retics.mp hv
    omega
  obtain ⟨x,hx,hi⟩ := child h v (by omega)
  have hr := edge_to_one_cover h.valid hx hi
  have hc := unary_cluster h hr (fun _ h' => unique_child hd (h'.arc h.valid) hx)
  have hdom : G.strictCluster v ⊆ G.strictCluster x := by
    intro i hh
    have main := (mem_strict_cluster_iff _ _).mp hh
    by_contra hn
    have hy : ¬ G.dominates x (G.leaf i) := fun h' => hn ((mem_strict_cluster_iff _ _).mpr h')
    unfold dominates at hy
    push Not at hy
    obtain ⟨p,hp,hn'⟩ := hy
    obtain ⟨pre,post,eq,_,hs⟩ := path_split hp (main p hp)
    rcases post with _ | ⟨w,post⟩
    · have hv' : v = G.leaf i := Option.some.inj hs.2.1
      rw [hv',leaf_out h] at hd
      contradiction
    have he := unique_child hd hx (List.isChain_cons_cons.mp hs.chain).1
    exact hn' (by simp [eq,he])
  exact ⟨x,hi,Prod.ext hc.symm (Subset.antisymm
    (dominates_cluster_subset (dom_child h.2.2.1 hi hx)) hdom)⟩

theorem Skeleton.weight_le {e : G.Vertex ≃ H.Vertex} (a : Skeleton G H e)
    {x : G.Vertex} {y : H.Vertex} (hp : G.profile x = H.profile y)
    (hd : G.inDegree x = H.inDegree y) (i : Fin n) :
    G.weight x (G.leaf i) ≤ H.weight y (H.leaf i) := by
  have ret (u) (hu : 2 ≤ G.inDegree u) : u ∈ G.retics := by
    rw [mem_retics]
    have := deg a.left u
    omega
  have cc (u) (hu : u ∈ G.retics) : G.cluster u = H.cluster (e u) :=
    congrArg Prod.fst (a.retic hu).2
  refine weight_map e (fun _ _ _ _ eq => e.injective eq)
    (fun u hu => (mem_retics.mp (a.retic (ret _ hu)).1).ge) ?_ ?_ ?_
  · intro v hv hr
    by_cases hx : v = x
    · subst v
      have hx' := (a.retic (ret _ hv))
      have hy : y ∈ H.retics := mem_retics.mpr (hd.symm.trans (mem_retics.mp (ret _ hv)))
      rw [retic_unique a.right hx'.1 hy (congrArg Prod.fst (hx'.2.symm.trans hp))]
      exact reaches_self _
    apply reaches_cluster a.right
    rw [← cc _ (ret _ hv),← (show G.cluster x = H.cluster y from congrArg Prod.fst hp)]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨reaches_cluster_subset hr,fun eh =>
      (by have := same_cluster_ordinary a.left hr (Ne.symm hx) eh.symm;omega)⟩
  · intro v hv hr
    rw [← mem_cluster_iff,← cc _ (ret _ hv),mem_cluster_iff]
    exact hr
  · intro u v hu hv hr
    by_cases h : u = v
    · rw [h];exact reaches_self _
    apply reaches_cluster a.right
    rw [← cc _ (ret _ hv),← cc _ (ret _ hu)]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨reaches_cluster_subset hr,fun eh =>
      h (retic_unique a.left (ret _ hu) (ret _ hv) eh.symm)⟩

theorem Skeleton.subset {e : G.Vertex ≃ H.Vertex} (a : Skeleton G H e) (flag : Bool) :
    G.detailSet flag ⊆ H.detailSet flag := by
  rintro key ⟨x,rfl,hx⟩
  obtain ⟨y,hp,hd⟩ : ∃ y, G.profile x = H.profile y ∧ G.inDegree x = H.inDegree y := by
    by_cases hr : x ∈ G.retics
    · exact ⟨e x,(a.retic hr).2,(mem_retics.mp hr).trans (mem_retics.mp (a.retic hr).1).symm⟩
    have hh : G.inDegree x = 1 := by
      rw [mem_retics] at hr
      have := deg a.left x
      omega
    have hi := mem_support_iff (G:=G) |>.mpr ⟨x,rfl,hx⟩
    rw [a.support,mem_support_iff] at hi
    obtain ⟨v,hv,hd⟩ := hi
    by_cases hm : v ∈ H.retics
    · obtain ⟨y,h₁,h₂⟩ := retic_ordinary_copy a.right hm
      exact ⟨y,(h₂.trans hv).symm,hh.trans h₁.symm⟩
    exact ⟨v,hv.symm,by rw [mem_retics] at hm;have := deg a.right v;omega⟩
  refine ⟨y,?_,hd ▸ hx⟩
  have hw (i) := (a.weight_le hp hd i).antisymm (a.symm.weight_le hp.symm hd.symm i)
  unfold Network.detail
  simp only [hp,hw]

theorem weighted_sets {n : ℕ} (G H : Network n) (h : G.treeChildBinary)
    (t : H.treeChildBinary) (flag : Bool) :
    G.detailSet flag = H.detailSet flag ↔ G.support = H.support := by
  refine ⟨forget_set,fun e => ?_⟩
  obtain ⟨f,hf⟩ := make_skeleton h t e
  exact Set.Subset.antisymm (hf.subset flag) (hf.symm.subset flag)

end TripartitionFibresChallenge
