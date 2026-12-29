module

public import TripartitionFibres.Hasse

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G H : Network n}

namespace Network
variable {u v : G.Vertex} {x y : H.Vertex}

def block (G : Network n) (a : Profile n) := univ.filter (fun v => G.profile v = a)

@[simp] theorem mem_block {a : Profile n} : v ∈ G.block a ↔ G.profile v = a :=
  by simp [block]

def firstIn (G : Network n) (v : G.Vertex) : Prop :=
  ∀ u, G.profile u = G.profile v → G.reaches v u

def lastIn (G : Network n) (v : G.Vertex) : Prop :=
  ∀ u, G.profile u = G.profile v → G.reaches u v

theorem chain_compare (h : G.treeChildBinary) (e : G.profile u = G.profile v) :
    G.reaches u v ∨ G.reaches v u :=
  visible_comparable h.valid (visible h v) (congrArg Prod.fst e.symm).le

theorem first_exists (h : G.treeChildBinary) (v : G.Vertex) :
    ∃ u, G.firstIn u ∧ G.profile u = G.profile v := by
  obtain ⟨u,hu,hm⟩ := exists_min_image (G.block (G.profile v)) (fun w => (G.anc w).card)
    ⟨v,mem_block.mpr rfl⟩
  have he := mem_block.mp hu
  refine ⟨u, fun x hx => ?_,he⟩
  rcases chain_compare h hx with hr | hr
  · by_cases e : x = u
    · exact e.symm ▸ reaches_self _
    exact ((anc_lt h.valid hr e).not_ge (hm x (mem_block.mpr (hx.trans he)))).elim
  · exact hr

theorem last_exists (h : G.treeChildBinary) (v : G.Vertex) :
    ∃ u, G.lastIn u ∧ G.profile u = G.profile v := by
  obtain ⟨u,hu,hm⟩ := exists_max_image (G.block (G.profile v)) (fun w => (G.anc w).card)
    ⟨v,mem_block.mpr rfl⟩
  have he := mem_block.mp hu
  refine ⟨u, fun x hx => ?_,he⟩
  rcases chain_compare h hx with hr | hr
  · exact hr
  · by_cases e : u = x
    · exact e.symm ▸ reaches_self _
    exact ((anc_lt h.valid hr e).not_ge (hm x (mem_block.mpr (hx.trans he)))).elim

theorem other_ordinary (h : G.treeChildBinary) (hf : G.firstIn u)
    (he : G.profile u = G.profile v) (hn : u ≠ v) : G.inDegree v = 1 :=
  same_cluster_ordinary h (hf _ he.symm) hn (congrArg Prod.fst he)

theorem found (h : G.treeChildBinary) (t : H.treeChildBinary) (e : G.support = H.support)
    (u : G.Vertex) : ∃ x, G.profile u = H.profile x := by
  by_cases eq : u = G.root
  · exact ⟨H.root,by rw [eq,root_profile h.valid,root_profile t.valid]⟩
  have hs := (has_profile h.valid h.2.2.1 _).mpr ⟨u,rfl,eq⟩
  rw [e] at hs
  obtain ⟨x,hx,_⟩ := (has_profile t.valid t.2.2.1 _).mp hs
  exact ⟨x,hx.symm⟩

theorem reach_transfer (h : G.treeChildBinary) (t : H.treeChildBinary)
    (eu : G.profile u = H.profile x) (ev : G.profile v = H.profile y)
    (hn : G.profile u ≠ G.profile v) : G.reaches u v ↔ H.reaches x y := by
  have hm : H.profile x ≠ H.profile y := eu ▸ ev ▸ hn
  rw [(visible_order_formulas G h.valid u v (visible h u) (visible h v) hn).1,
    (visible_order_formulas H t.valid x y (visible t x) (visible t y) hm).1]
  unfold cluster strictCluster
  rw [eu,ev]

theorem cover_transfer (h : G.treeChildBinary) (t : H.treeChildBinary)
    (e : G.support = H.support) (eu : G.profile u = H.profile x)
    (ev : G.profile v = H.profile y) (hn : G.profile u ≠ G.profile v)
    (hcov : G.cover u v) (hx : H.lastIn x) (hy : H.firstIn y) :
    H.cover x y := by
  refine ⟨(reach_transfer h t eu ev hn).mp hcov.1,?_,fun z hz hz' => ?_⟩
  · exact fun he => hn (eu.trans ((congrArg H.profile he).trans ev.symm))
  by_cases a : H.profile z = H.profile x
  · exact Or.inl (reaches_antisymm t.valid (hx _ a) hz)
  by_cases b : H.profile z = H.profile y
  · exact Or.inr (reaches_antisymm t.valid hz' (hy _ b))
  obtain ⟨w,hw⟩ := found t h e.symm z
  have ha := (reach_transfer t h eu.symm hw (Ne.symm a)).mp hz
  have hb := (reach_transfer t h hw ev.symm b).mp hz'
  rcases hcov.2.2 w ha hb with rfl | rfl
  · exact (a (hw.trans eu)).elim
  · exact (b (hw.trans ev)).elim

theorem top_root (h : G.treeChildBinary) (t : H.treeChildBinary)
    (ev : G.profile v = H.profile y) (hy : H.firstIn y) (hr : v = G.root) :
    y = H.root := by
  rw [hr,root_profile h.valid] at ev
  exact reaches_antisymm t.valid (hy _ ((root_profile t.valid).trans ev)) (t.1 _)

theorem top_degree (h : G.treeChildBinary) (t : H.treeChildBinary)
    (e : G.support = H.support) (ev : G.profile v = H.profile y)
    (hv : G.firstIn v) (hy : H.firstIn y) : G.inDegree v = H.inDegree y := by
  by_cases eq : v = G.root
  · rw [top_root h t ev hy eq,eq,h.2.2.1,t.2.2.1]
  obtain ⟨u,_,hc⟩ := exists_cover h.valid (h.1 v) (Ne.symm eq)
  have hn : G.profile u ≠ G.profile v := fun hh =>
    hc.2.1 (reaches_antisymm h.valid hc.1 (hv u hh))
  obtain ⟨x,ex⟩ := found h t e u
  obtain ⟨w,hw,ew⟩ := last_exists t x
  have eu := ex.trans ew.symm
  have hc' := cover_transfer h t e eu ev hn hc hw hy
  have hiff : G.inDegree v = 1 ↔ H.inDegree y = 1 := by
    rw [hc.share h,hc'.share t]
    unfold strictCluster
    rw [eu,ev]
  have a := pos_in (hc.arc h.valid)
  have b := pos_in (hc'.arc t.valid)
  have c := deg h v
  have d := deg t y
  omega

theorem block_count (h : G.treeChildBinary) (hf : G.firstIn v) :
    G.multiplicity (G.profile v) + 1 = (G.block (G.profile v)).card + G.inDegree v := by
  have e : G.multiplicity (G.profile v) =
      ∑ x ∈ G.block (G.profile v), G.inDegree x := (sum_filter _ _).symm
  have hv := mem_block.mpr (rfl : G.profile v = G.profile v)
  have f : ∑ x ∈ (G.block (G.profile v)).erase v, G.inDegree x =
      ∑ _x ∈ (G.block (G.profile v)).erase v, 1 := by
    refine sum_congr rfl (fun x hx => ?_)
    obtain ⟨hne,he⟩ := mem_erase.mp hx
    exact other_ordinary h hf (mem_block.mp he).symm (Ne.symm hne)
  rw [e,← add_sum_erase _ _ hv,f,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  have := card_erase_add_one hv
  omega

theorem same_count (h : G.treeChildBinary) (t : H.treeChildBinary)
    (e : G.multiplicity = H.multiplicity) (u : G.Vertex) :
    (G.block (G.profile u)).card = (H.block (G.profile u)).card := by
  have es : G.support = H.support := by unfold support; rw [e]
  obtain ⟨v,hv,ev⟩ := first_exists h u
  obtain ⟨x,ex⟩ := found h t es v
  obtain ⟨y,hy,ey⟩ := first_exists t x
  have ee := ex.trans ey.symm
  have hd := top_degree h t es ee hv hy
  have a := block_count h hv
  have b := block_count t hy
  rw [e,hd] at a
  rw [← ee] at b
  rw [← ev]
  omega

end Network

end TripartitionFibresChallenge
