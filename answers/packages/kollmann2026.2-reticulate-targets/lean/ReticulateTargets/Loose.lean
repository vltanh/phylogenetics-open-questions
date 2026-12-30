module

public import ReticulateTargets.Normalize

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M P : Network} {u v w x y z : ℕ}

lemma Clean.rooted (h : N.Clean)
    (parents : ∀ x ∈ N.nodes, x ≠ N.root → ∃ y, N.E y x) : N.Rooted := by
  refine ⟨h,?_⟩
  intro v hv
  let bad := N.nodes.filter fun u => ¬N.Reaches N.root u
  by_contra hn
  have hb : v ∈ bad := mem_filter.mpr ⟨hv,hn⟩
  have more (x) (hx : x ∈ bad) : ∃ y ∈ bad, N.E y x := by
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    have he : x ≠ N.root := by rintro rfl; exact hb .refl
    obtain ⟨y,hy⟩ := parents _ hx he
    exact ⟨y,mem_filter.mpr ⟨hy.left,fun p => hb (p.tail hy)⟩,hy⟩
  let up (x : ℕ) := bad.filter fun y => N.Before y x
  obtain ⟨x,hx,min⟩ := exists_min_image bad (fun x => (up x).card) ⟨v,hb⟩
  obtain ⟨y,hy,he⟩ := more x hx
  have hh : up y ⊂ up x := by
    refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.tail he⟩, ?_⟩
    intro back
    exact h.acyc y (mem_filter.mp (back (mem_filter.mpr ⟨hy,he.path⟩))).2
  exact (card_lt_card hh).not_ge (min y hy)

lemma Rooted.parent (h : N.Rooted) (hv : v ∈ N.nodes) (hne : v ≠ N.root) :
    ∃ u, N.E u v := by
  cases h.conn _ hv with
  | refl => contradiction
  | tail _ e => exact ⟨_,e⟩

lemma Rooted.root_tip (h : N.Rooted) (hv : N.outDegree N.root = 0) : N.nodes = {N.root} := by
  ext v
  rw [mem_singleton]
  constructor
  · intro hn
    rcases (h.conn _ hn).cases_head with he|⟨x,hx,_⟩
    · exact he.symm
    exact (outdeg_zero.mp hv _ hx).elim
  rintro rfl
  exact root_mem _

lemma Can.out_le (_h : N.Can x y) (v : ℕ) :
    (N.splice x y).outDegree v ≤ N.outDegree v := by
  by_cases he : v = x
  · subst v
    have h₀ : (N.splice x y).outDegree x = 0 :=
      outdeg_zero.mpr fun _ e => (splice_edge.mp e).1 rfl
    rw [h₀]; exact Nat.zero_le _
  rw [outDegree, splice_children he]
  exact card_image_le

lemma Can.in_le (h : N.Can x y) (hc : N.Clean) (v : ℕ) :
    (N.splice x y).inDegree v ≤ N.inDegree v := by
  have hn := hc.ne h.edge
  by_cases he : v = x
  · subst v
    have h₀ : (N.splice x y).inDegree x = 0 :=
      indeg_zero.mpr fun _ e => ((splice_edge' hn).mp e).2.1 rfl
    rw [h₀]; exact Nat.zero_le _
  rw [inDegree, splice_parents hn h he, inDegree]
  split
  · subst v
    have hi : (N.parents x).card ≤ 1 := by
      rcases h.incoming with e|e
      · subst x
        rw [parents_empty.mpr hc.root]; simp
      exact le_of_eq e
    have hb := card_union_le ((N.parents y).erase x) (N.parents x)
    have hpos := card_erase_add_one (mem_parents.mpr h.edge)
    exact card_erase_le.trans (by omega)
  exact le_rfl

lemma Can.leaves (h : N.Can x y) (hc : N.Rooted) :
    (N.splice x y).leaves = N.leaves := by
  ext v
  simp only [mem_leaf, h.nodes_eq hc, mem_erase]
  by_cases he : v = x
  · subst v
    have := out_pos h.edge
    omega
  simp [he,outDegree,splice_children he]

lemma Moves.rooted (h : N.Moves M) (hc : N.Rooted) : M.Rooted := by
  cases h with
  | refl => exact hc
  | tail _ e => exact e.target

lemma Moves.leaves (h : N.Moves M) : M.leaves = N.leaves := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨hc,x,y,k,rfl⟩ := e
    exact (k.leaves hc).trans ih

lemma Moves.nodes_sub (h : N.Moves M) : M.nodes ⊆ N.nodes := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ e ih =>
    obtain ⟨hc,x,y,k,rfl⟩ := e
    exact (k.nodes_sub hc.toClean).trans ((erase_subset _ _).trans ih)

lemma Moves.in_le (h : N.Moves M) (v : ℕ) : M.inDegree v ≤ N.inDegree v := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih =>
    obtain ⟨hc,x,y,k,rfl⟩ := e
    exact (k.in_le hc.toClean v).trans ih

lemma Moves.out_le (h : N.Moves M) (v : ℕ) : M.outDegree v ≤ N.outDegree v := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih =>
    obtain ⟨_,x,y,k,rfl⟩ := e
    exact (k.out_le v).trans ih

structure Loose (N : Network) : Prop extends N.Rooted where
  deg (x : ℕ) : x ∈ N.nodes → N.outDegree x ≤ 2 ∧ N.inDegree x + N.outDegree x ≤ 3
  leaf (x : ℕ) : x ∈ N.leaves → N.inDegree x ≤ 1

lemma Binary.loose (h : N.Binary) : N.Loose := by
  refine ⟨h.rooted,?_,?_⟩
  · intro x hx
    have := h.degrees hx
    omega
  intro x hx
  obtain ⟨hn,ho⟩ := mem_leaf.mp hx
  have := h.degrees hn
  omega

lemma Moves.loose (h : N.Moves M) (hc : N.Loose) : M.Loose := by
  refine ⟨h.rooted hc.toRooted,?_,?_⟩
  · intro v hv
    have := hc.deg v (h.nodes_sub hv)
    have := h.out_le v
    have := h.in_le v
    omega
  intro v hv
  rw [h.leaves] at hv
  exact (h.in_le v).trans (hc.leaf v hv)

lemma Loose.binary (h : N.Loose) (k : N.Stable) : N.Binary := by
  refine ⟨indeg_zero.mpr h.root,?_,h.acyc,?_⟩
  · have hd := h.deg _ (root_mem _)
    by_cases hr : N.outDegree N.root = 0
    · exact .inr (h.root_tip hr)
    have hn : N.outDegree N.root ≠ 1 := by
      intro he
      obtain ⟨y,hy⟩ := out_one.mp he
      exact k _ _ ⟨hy,.inl rfl⟩
    omega
  intro v hv ne
  have hd := h.deg v hv
  obtain ⟨u,hu⟩ := h.parent hv ne
  have hi := in_pos hu
  have hl : N.outDegree v = 0 → N.inDegree v ≤ 1 :=
    fun e => h.leaf _ (mem_leaf.mpr ⟨hv,e⟩)
  have hu' : N.outDegree v = 1 → N.inDegree v ≠ 1 := by
    intro he he'
    obtain ⟨y,hy⟩ := out_one.mp he
    exact k _ _ ⟨hy,.inr he'⟩
  omega

lemma Moves.ret_subset (h : N.Moves M) (hc : N.Loose) :
    M.reticulations ⊆ N.reticulations := by
  intro v hv
  obtain ⟨hn,hi⟩ := mem_ret.mp hv
  have nn := h.nodes_sub hn
  have ho := hc.deg v nn
  have hl : N.outDegree v = 0 → N.inDegree v ≤ 1 :=
    fun e => hc.leaf _ (mem_leaf.mpr ⟨nn,e⟩)
  have := h.in_le v
  exact mem_ret.mpr ⟨nn,by omega⟩

end
end Network
end ReticulateTargets
