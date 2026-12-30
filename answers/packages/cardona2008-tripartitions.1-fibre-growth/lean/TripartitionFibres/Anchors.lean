module

public import TripartitionFibres.Multisets

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G H : Network n}
namespace Network
variable {u v x : G.Vertex}

def ends (G : Network n) (x : G.Vertex) := ∀ y, G.cluster y = G.cluster x → G.reaches y x
def forks (G : Network n) :=
  univ.filter fun x => G.ends x ∧ 0 < G.outDegree x
@[simp] theorem mem_forks : x ∈ G.forks ↔ G.ends x ∧ 0 < G.outDegree x := by simp [forks]

theorem reaches_cluster (h : G.treeChildBinary) (he : G.cluster v ⊂ G.cluster u) :
    G.reaches u v :=
  (visible_comparable h.valid (visible h v) he.1).resolve_right
    (fun hr => he.2 (reaches_cluster_subset hr))

theorem chain_end (h : G.treeChildBinary) (u : G.Vertex) :
    ∃ v, G.ends v ∧ G.cluster v = G.cluster u := by
  let s := univ.filter fun x => G.cluster x = G.cluster u
  obtain ⟨v,hv,hm⟩ := exists_max_image s (fun w => (G.anc w).card)
    ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have e := (mem_filter.mp hv).2
  refine ⟨v,fun x hx => ?_,e⟩
  rcases visible_comparable h.valid (visible h v) hx.ge with hh | hh
  · exact hh
  by_cases he : v = x
  · exact he.symm ▸ reaches_self _
  exact ((anc_lt h.valid hh he).not_ge
    (hm x (mem_filter.mpr ⟨mem_univ _,hx.trans e⟩))).elim

theorem ends.unique (h : G.treeChildBinary) (hu : G.ends u)
    (hv : G.ends v) (e : G.cluster u = G.cluster v) : u = v :=
  reaches_antisymm h.valid (hv u e) (hu v e.symm)

theorem ends.last (he : G.ends u) : G.lastIn u :=
  fun x hx => he x (congrArg Prod.fst hx)

theorem ends.leaf (G : Network n) (i : Fin n) : G.ends (G.leaf i) := by
  intro y hy
  apply (mem_cluster_iff _ _).mp
  rw [hy]
  exact (mem_cluster_iff _ _).mpr (reaches_self _)

theorem unary_cluster (h : G.treeChildBinary) (hc : G.cover u v)
    (hn : ∀ x, G.cover u x → x = v) : G.cluster u = G.cluster v := by
  refine Subset.antisymm ?_ (reaches_cluster_subset hc.1)
  intro i hi
  have hr := (mem_cluster_iff _ _).mp hi
  have ne : u ≠ G.leaf i := fun e => ((pos_out (hc.arc h.valid)).ne' (e.symm ▸ leaf_out h i))
  let s := univ.filter fun y => G.reaches u y ∧ y ≠ u ∧ G.reaches y (G.leaf i)
  obtain ⟨x,hx,hm⟩ := exists_min_image s (fun y => (G.anc y).card)
    ⟨G.leaf i,mem_filter.mpr ⟨mem_univ _,hr,Ne.symm ne,reaches_self _⟩⟩
  obtain ⟨_,hu,hx,hi'⟩ := mem_filter.mp hx
  have hx' : G.cover u x := by
    refine ⟨hu,Ne.symm hx,fun z hz hz' => ?_⟩
    by_cases e : z = u
    · exact Or.inl e
    right
    by_contra he
    exact (anc_lt h.valid hz' he).not_ge
      (hm z (mem_filter.mpr ⟨mem_univ _,hz,e,reaches_trans hz' hi'⟩))
  exact (mem_cluster_iff _ _).mpr (hn x hx' ▸ hi')

theorem cover.to_hybrid (h : G.treeChildBinary) (c : G.cover u v) (hd : G.inDegree v = 2) :
    u ∈ G.forks := by
  refine mem_forks.mpr ⟨fun y hy => ?_,pos_out (c.arc h.valid)⟩
  rcases visible_comparable h.valid (visible h u) hy.ge with hr | hr
  · exact hr
  have hs : G.cluster v ⊂ G.cluster y := by
    rw [hy]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨reaches_cluster_subset c.1,
      fun he => by have := c.same_cluster h he.symm;omega⟩
  rcases c.2.2 y hr (reaches_cluster h hs) with rfl | rfl
  · exact reaches_self _
  · exact (hs.2 (Subset.refl _)).elim

theorem ends_iff (h : G.treeChildBinary) :
    G.ends u ↔ u ∉ G.retics ∧ u ∉ G.senders := by
  constructor
  · intro hu
    constructor
    · intro hm
      have hd : G.outDegree u = 1 := by
        have := mem_retics.mp hm
        have := deg h u
        omega
      obtain ⟨v,hv,hi⟩ := child h u (by omega)
      have hc := edge_to_one_cover h.valid hv hi
      have he := unary_cluster h hc (fun _ c => unique_child hd (c.arc h.valid) hv)
      exact hc.2.1 (reaches_antisymm h.valid hc.1 (hu _ he.symm))
    · intro hm
      obtain ⟨w,b⟩ := mem_senders.mp hm
      obtain ⟨v,hv,hi⟩ := child h u (pos_out b.1)
      have hc := edge_to_one_cover h.valid hv hi
      have hn : v ≠ w := fun e => b.2 (e ▸ hc)
      have he := unary_cluster h hc (fun x c =>
        (pair_forced (s := G.succ u) (b.outD h) (mem_succ.mpr hv)
          (mem_succ.mpr b.1) hn (mem_succ.mpr (c.arc h.valid))).resolve_right
          (fun e => b.2 (e ▸ c)))
      exact hc.2.1 (reaches_antisymm h.valid hc.1 (hu _ he.symm))
  · rintro ⟨hr,hs⟩ y hy
    rcases visible_comparable h.valid (visible h u) hy.ge with hu | hu
    · exact hu
    by_cases e : u = y
    · exact e ▸ reaches_self _
    obtain ⟨p,hp⟩ := hu
    rcases first_edge hp with he | ⟨v,hv,hvy⟩
    · exact (e he.1).elim
    have hd : G.outDegree u = 2 := by
      have hh : G.inDegree u ≠ 2 := fun eq => hr (mem_retics.mpr eq)
      have := pos_out hv
      have := deg h u
      omega
    have hc : ∀ z, G.arc u z = true → G.cover u z :=
      fun z hz => by_contradiction fun c => hs (mem_senders.mpr ⟨z,hz,c⟩)
    have hvu : G.cluster v = G.cluster u := Subset.antisymm
      (reaches_cluster_subset (edge_reaches hv)) (hy ▸ reaches_cluster_subset hvy)
    obtain ⟨z,hz,hne⟩ : ∃ z, G.arc u z = true ∧ z ≠ v := by
      have h₁ : 0 < ((G.succ u).erase v).card := by rw [card_erase_of_mem (mem_succ.mpr hv),card_succ,hd];omega
      obtain ⟨z,hz⟩ := card_pos.mp h₁
      exact ⟨z,mem_succ.mp (mem_erase.mp hz).2,(mem_erase.mp hz).1⟩
    have hsub : G.cluster z ⊆ G.cluster v := hvu.symm ▸ reaches_cluster_subset (edge_reaches hz)
    rcases visible_comparable h.valid (visible h z) hsub with hvz | hzv
    · rcases (hc z hz).2.2 v (edge_reaches hv) hvz with a | a
      · exact ((hc _ hv).2.1 a.symm).elim
      · exact (hne a.symm).elim
    · rcases (hc v hv).2.2 z (edge_reaches hz) hzv with a | a
      · exact ((hc _ hz).2.1 a.symm).elim
      · exact (hne a).elim

theorem retic_first (h : G.treeChildBinary) (hm : u ∈ G.retics) : G.firstIn u := by
  intro x hx
  rcases chain_compare h hx with hr | hr
  · by_cases e : x = u
    · exact e.symm ▸ reaches_self _
    have := same_cluster_ordinary h hr e (congrArg Prod.fst hx)
    have := mem_retics.mp hm
    omega
  · exact hr

theorem forks_card (h : G.treeChildBinary) :
    G.forks.card + G.senders.card + n + G.retics.card =
      Fintype.card G.Vertex := by
  have part (u : G.Vertex) : (if u ∈ G.forks then 1 else 0) + (if u ∈ G.senders then 1 else 0) +
      (if u ∈ G.tips then 1 else 0) + (if u ∈ G.retics then 1 else 0) = 1 := by
    simp only [mem_forks,ends_iff h,mem_tips,mem_retics]
    have hd := deg h u
    have ht : u ∈ G.senders → G.outDegree u = 2 := by
      intro hm
      obtain ⟨v,hv⟩ := mem_senders.mp hm
      exact hv.outD h
    by_cases hu : u ∈ G.senders
    · have := ht hu
      have hn : G.inDegree u ≠ 2 := by omega
      simp [hu,this,hn]
    · rcases hd with ⟨_,a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,hu]
  have he := sum_congr (rfl : (univ : Finset G.Vertex) = _) (fun u _ => part u)
  simpa only [tips_card h,sum_add_distrib,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter,sum_const,
    card_univ,nsmul_eq_mul,mul_one] using he

end Network

namespace Network
variable {u v w : G.Vertex} {x y : H.Vertex}

theorem end_match (h : G.treeChildBinary) (t : H.treeChildBinary) (e : G.support = H.support)
    (hu : G.ends u) : ∃ x, H.ends x ∧ G.profile u = H.profile x := by
  obtain ⟨x,he⟩ := found h t e u
  obtain ⟨y,hy,fy⟩ := chain_end t x
  have hh : G.cluster u = H.cluster y := (congrArg Prod.fst he).trans fy.symm
  refine ⟨y,hy,?_⟩
  by_contra hn
  obtain ⟨z,hz⟩ := found t h e.symm y
  have hu' := hu z (((congrArg Prod.fst hz).symm).trans hh.symm)
  have hv := (reach_transfer h t hz.symm he (fun eq => hn (eq.symm.trans hz.symm))).mp hu'
  exact hn (he.trans (congrArg H.profile (reaches_antisymm t.valid (hy x fy.symm) hv)))

theorem retic_match (h : G.treeChildBinary) (t : H.treeChildBinary)
    (e : G.support = H.support) (hu : u ∈ G.retics) :
    ∃ x, x ∈ H.retics ∧ G.profile u = H.profile x := by
  obtain ⟨x,hx⟩ := found h t e u
  obtain ⟨y,hy,ey⟩ := first_exists t x
  have eu := hx.trans ey.symm
  exact ⟨y,mem_retics.mpr ((top_degree h t e eu (retic_first h hu) hy).symm.trans
    (mem_retics.mp hu)),eu⟩

theorem retic_unique (h : G.treeChildBinary) (hu : u ∈ G.retics)
    (hv : v ∈ G.retics) (e : G.cluster u = G.cluster v) : u = v := by
  rcases visible_comparable h.valid (visible h v) e.ge with hr | hr
  · by_contra he
    have := same_cluster_ordinary h hr he e
    have := mem_retics.mp hv
    omega
  · by_contra he
    have := same_cluster_ordinary h hr (Ne.symm he) e.symm
    have := mem_retics.mp hu
    omega

theorem bypass.single (h : G.treeChildBinary) {x₁ x₂ : G.Vertex} (b : G.bypass u v)
    (c : G.cover x₁ v) (d : G.cover x₂ v) : x₁ = x₂ := by
  have hn : u ≠ x₁ := fun eq => b.2 (eq.symm ▸ c)
  rcases pair_forced (s := G.pred v) (b.inD h) (mem_pred.mpr b.1)
    (mem_pred.mpr (c.arc h.valid)) hn (mem_pred.mpr (d.arc h.valid)) with he | he
  · exact (b.2 (he ▸ d)).elim
  · exact he.symm

theorem covers_correspond (h : G.treeChildBinary) (t : H.treeChildBinary)
    (e : G.support = H.support) (hv : v ∈ G.retics) (hy : y ∈ H.retics)
    (ev : G.profile v = H.profile y) (hc : G.cover u v) :
    ∃ x, H.cover x y ∧ G.profile u = H.profile x := by
  have ha := (mem_forks.mp (hc.to_hybrid h (mem_retics.mp hv))).1
  obtain ⟨x,hx,ex⟩ := end_match h t e ha
  have hn : G.profile u ≠ G.profile v := fun hp =>
    hc.2.1 (reaches_antisymm h.valid hc.1 (ha v (congrArg Prod.fst hp.symm)))
  exact ⟨x,cover_transfer h t e ex ev hn hc hx.last (retic_first t hy),ex⟩

theorem bypass_match (h : G.treeChildBinary) (t : H.treeChildBinary)
    (e : G.support = H.support) (b : G.bypass u v) :
    ∃ x y, H.bypass x y ∧ G.profile v = H.profile y := by
  have hv := mem_retics.mpr (b.inD h)
  obtain ⟨y,hy,ey⟩ := retic_match h t e hv
  by_contra hn
  have ha (x) (he : H.arc x y = true) : H.cover x y :=
    by_contradiction fun c => hn ⟨x,y,⟨he,c⟩,ey⟩
  obtain ⟨p,q,hpq,hp⟩ := card_eq_two.mp (show (H.pred y).card = 2 from mem_retics.mp hy)
  have cp := ha p (mem_pred.mp (by rw [hp];simp))
  have cq := ha q (mem_pred.mp (by rw [hp];simp))
  obtain ⟨z,hz,ez⟩ := covers_correspond t h e.symm hy hv ey.symm cp
  obtain ⟨w,hw,ew⟩ := covers_correspond t h e.symm hy hv ey.symm cq
  rw [b.single h hz hw] at ez
  exact hpq (ends.unique t (mem_forks.mp (cp.to_hybrid t (mem_retics.mp hy))).1
    (mem_forks.mp (cq.to_hybrid t (mem_retics.mp hy))).1
    (congrArg Prod.fst (ez.trans ew.symm)))

theorem primary_unique (h : G.treeChildBinary) (hu : G.cover w u) (hv : G.cover w v)
    (a : u ∈ G.retics) (b : v ∈ G.retics) : u = v := by
  obtain ⟨z,hz,hd⟩ := child h w (pos_out (hu.arc h.valid))
  have ne : z ≠ u := fun e => by rw [e,mem_retics.mp a] at hd;contradiction
  have ho : G.outDegree w = 2 := by
    have hn : G.outDegree w ≠ 1 := fun e => ne (unique_child e hz (hu.arc h.valid))
    have := pos_out hz
    have := deg h w
    omega
  rcases pair_forced (s := G.succ w) ho (mem_succ.mpr hz) (mem_succ.mpr (hu.arc h.valid))
      ne (mem_succ.mpr (hv.arc h.valid)) with e | e
  · exact (by rw [← e,mem_retics.mp b] at hd;contradiction)
  · exact e.symm
end Network

end TripartitionFibresChallenge
