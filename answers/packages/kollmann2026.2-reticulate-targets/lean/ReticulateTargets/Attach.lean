module

public import ReticulateTargets.Fill

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {B H T U : Network} {a b c x y : ℕ}

def tip (x : ℕ) : Network := ⟨x,∅⟩

@[simp] lemma tip_nodes (x : ℕ) : (tip x).nodes = {x} := by simp [nodes,tip]
@[simp] lemma tip_leaves (x : ℕ) : (tip x).leaves = {x} := empty_leaves rfl
@[simp] lemma tip_ret (x : ℕ) : (tip x).reticulations = ∅ := by
  simp [reticulations,tip,nodes,inDegree,parents]

lemma tip_binary (x : ℕ) : (tip x).Binary := by
  refine ⟨by simp [tip,E,arcRel],.inr (tip_nodes _),?_,?_⟩
  · intro v hv
    cases hv with
    | single e => exact notMem_empty _ e
    | tail _ e => exact notMem_empty _ e
  intro v hv he
  exact (he (mem_singleton.mp ((tip_nodes x) ▸ hv))).elim

lemma tip_of_empty (h : B.arcs = ∅) : B = tip B.root := ext rfl h

lemma tip_of_root (h : B.Rooted) (hr : B.root ∈ B.leaves) : B = tip B.root := by
  apply tip_of_empty
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ e
  have he : B.E a b := e
  have := he.left
  rw [h.root_tip (mem_leaf.mp hr).2,mem_singleton] at this
  exact (outdeg_zero.mp (mem_leaf.mp hr).2) _ (this ▸ he)

lemma fill_tip (x : ℕ) (H : Network) : (tip x).fill x H = H := by
  simp [fill,tip]

lemma Link.end_fill (h : B.Link x (tip y)) :
    B.fill x (tip y) = B.ren (Equiv.swap x y) := by
  refine ext (h.remap_eq (root_mem B)) ?_
  simp only [fill,tip,union_empty,ren]
  apply image_congr
  rintro ⟨a,b⟩ he
  have e : B.E a b := he
  exact Prod.ext ((remap_ne (h.not_tail e)).symm.trans (h.remap_eq e.left))
    (h.remap_eq e.right)

lemma Link.top_edge (h : B.Link x H) (ne : b ∉ H.nodes)
    (e : (B.fill x H).E a b) : B.E a b ∧ a ∉ H.nodes := by
  rcases fill_edge.mp e with ⟨u,hu,rfl⟩|e
  · by_cases he : u = x
    · subst u; rw [remap_same] at ne; exact (ne (root_mem _)).elim
    rw [remap_ne he]; exact ⟨hu,h.free hu⟩
  exact (ne e.right).elim

lemma Link.top_path (h : B.Link x H) (e : (B.fill x H).Before a b) (ne : b ∉ H.nodes) :
    B.Before a b ∧ a ∉ H.nodes := by
  induction e with
  | single he =>
    have hh := h.top_edge ne he
    exact ⟨hh.1.path,hh.2⟩
  | tail _ he ih =>
    have hh := h.top_edge ne he
    exact ⟨(ih hh.2).1.tail hh.1,(ih hh.2).2⟩

lemma Link.bottom_path (h : B.Link x H) (e : (B.fill x H).Before a b)
    (ha : a ∈ H.nodes) : H.Before a b ∧ b ∈ H.nodes := by
  induction e with
  | single he =>
    have hh := (h.edge ha).mp he
    exact ⟨hh.path,hh.right⟩
  | tail _ he ih =>
    have hh := (h.edge ih.2).mp he
    exact ⟨ih.1.tail hh,hh.right⟩

lemma Link.rooted (h : B.Link x H) (hb : B.Rooted) (hh : H.Rooted) : (B.fill x H).Rooted := by
  by_cases r : B.root = x
  · have eq : B = tip x := (tip_of_root hb (r.symm ▸ h.hole)).trans (congrArg tip r)
    rw [eq,fill_tip]
    exact hh
  have hr : (B.fill x H).root = B.root := remap_ne r
  have ne := h.above (root_mem _) r
  refine Clean.rooted ⟨?_,?_⟩ ?_
  · intro v e
    rw [hr] at e
    exact hb.root _ (h.top_edge ne e).1
  · intro v hv
    by_cases hn : v ∈ H.nodes
    · exact hh.acyc _ (h.bottom_path hv hn).1
    exact hb.acyc _ (h.top_path hv hn).1
  intro v hv e
  rw [hr] at e
  rw [h.nodes,mem_union,mem_erase] at hv
  rcases hv with ⟨hn,hv⟩|hv
  · obtain ⟨a,ha⟩ := hb.parent hv e
    exact ⟨a,fill_edge.mpr (.inl ⟨v,ha,remap_ne hn⟩)⟩
  by_cases i : v = H.root
  · obtain ⟨a,ha⟩ := hb.parent (mem_leaf.mp h.hole).1 (Ne.symm r)
    exact ⟨a,fill_edge.mpr (.inl ⟨x,ha,(remap_same x H.root).trans i.symm⟩)⟩
  obtain ⟨a,ha⟩ := hh.parent hv i
  exact ⟨a,fill_edge.mpr (.inr ha)⟩

lemma Link.leaves (h : B.Link x H) :
    (B.fill x H).leaves = B.leaves.erase x ∪ H.leaves := by
  ext v
  simp only [mem_leaf,h.nodes,mem_union,mem_erase]
  constructor
  · rintro ⟨⟨ne,hv⟩|hv,ho⟩
    · exact .inl ⟨ne,hv,(h.arity hv ne).symm.trans ho⟩
    exact .inr ⟨hv,by rw [outDegree,h.row hv] at ho;exact ho⟩
  rintro (⟨ne,hv,ho⟩|⟨hv,ho⟩)
  · exact ⟨.inl ⟨ne,hv⟩,(h.arity hv ne).trans ho⟩
  exact ⟨.inr hv,by rw [outDegree,h.row hv];exact ho⟩

lemma Link.binary (h : B.Link x H) (hb : B.Binary) (hh : H.Binary) :
    (B.fill x H).Binary := by
  by_cases r : B.root = x
  · have eq : B = tip x := (tip_of_root hb.rooted (r.symm ▸ h.hole)).trans (congrArg tip r)
    rw [eq,fill_tip]; exact hh
  have hr : (B.fill x H).root = B.root := remap_ne r
  have hc := h.rooted hb.rooted hh.rooted
  refine ⟨indeg_zero.mpr hc.root,.inl ?_,hc.acyc,?_⟩
  · rw [hr,h.arity (root_mem _) r]
    rcases hb.2.1 with e|e
    · exact e
    have := (mem_leaf.mp h.hole).1
    rw [e,mem_singleton] at this
    exact (r this.symm).elim
  intro v hv ne
  rw [hr] at ne
  rw [h.nodes,mem_union,mem_erase] at hv
  rcases hv with ⟨hn,hv⟩|hv
  · rw [h.arity hv hn,inDegree,h.top_col hv hn]
    exact hb.degree hv ne
  rw [outDegree,h.row hv,inDegree]
  by_cases e : v = H.root
  · subst v
    rw [h.root_col hh.clean]
    exact .inl ⟨hb.one_leaf_parent h.hole (Ne.symm r),hh.root_degree⟩
  rw [h.bottom_col hv e]
  exact hh.degree hv e

lemma Link.ret (h : B.Link x H) (hb : B.Binary) (hh : H.Binary) :
    (B.fill x H).reticulations = B.reticulations ∪ H.reticulations := by
  have lx := hb.loose.leaf _ h.hole
  ext v
  simp only [mem_ret,h.nodes,mem_union,mem_erase]
  constructor
  · rintro ⟨⟨ne,hv⟩|hv,hi⟩
    · rw [inDegree,h.top_col hv ne] at hi; exact .inl ⟨hv,hi⟩
    by_cases e : v = H.root
    · subst v; rw [inDegree,h.root_col hh.clean] at hi
      unfold inDegree at lx; omega
    rw [inDegree,h.bottom_col hv e] at hi
    exact .inr ⟨hv,hi⟩
  rintro (⟨hv,hi⟩|⟨hv,hi⟩)
  · have ne : v ≠ x := by rintro rfl;omega
    exact ⟨.inl ⟨ne,hv⟩,by rw [inDegree,h.top_col hv ne]; exact hi⟩
  have ne : v ≠ H.root := by intro e; rw [e,hh.1] at hi; contradiction
  exact ⟨.inr hv,by rw [inDegree,h.bottom_col hv ne]; exact hi⟩

end
end Network
end ReticulateTargets
