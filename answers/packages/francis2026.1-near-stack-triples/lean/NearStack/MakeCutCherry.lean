module

public import NearStack.Restore
public import NearStack.Cherry

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N M : Network} {a b p q r g c u v x y : ℤ}

namespace Ordinary

lemma parent_tree (hN : N.Normal) (h : Ordinary N a b p) : p ∉ N.retics :=
  fun hp => h.ne (child_eq (retic_out hN hp) h.pa h.pb)

lemma root_children (hN : N.Normal) (h : Ordinary N a b p) (hr : p = N.root)
    (hx : x ∈ N.nodes) : x = p ∨ x = a ∨ x = b := by
  have t := root_reachable hN hx
  rw [←hr] at t
  rcases t.cases_head with e | ⟨v,e,t'⟩
  · exact .inl e.symm
  right
  rcases binary_children (tree_out hN h.pa (h.parent_tree hN)) h.pa h.pb h.ne e with e|e
  · exact .inl (leaf_last h.la (e ▸ t')).symm
  exact .inr (leaf_last h.lb (e ▸ t')).symm

lemma root_labels (hN : N.Normal) (h : Ordinary N a b p) (hr : p = N.root) :
    N.leaves ⊆ {a,b} := by
  intro x hx
  rcases h.root_children hN hr (mem_filter.mp hx).1 with rfl | he
  · exact (no_leaf_edge hx h.pa).elim
  exact mem_insert.mpr (he.imp_right mem_singleton.mpr)

lemma tiny_root (hN : N.Normal) (h : Ordinary N a b p) (hs : N.leaves.card ≤ 2) :
    p = N.root := by
  have size : N.leaves.card = 2 := by
    have le : ({a,b} : Finset ℤ) ⊆ N.leaves := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact h.la
      exact h.lb
    exact le_antisymm hs ((card_pair h.ne).symm.le.trans (card_le_card le))
  have out : N.outDegree N.root = 2 := by
    rcases hN.2.1 with out | honly
    · exact out
    have ha := head_node h.pa
    rw [honly,mem_singleton] at ha
    exact (head_nonroot hN h.pa ha).elim
  obtain ⟨x,e,ix⟩ := hN.2.2.2.2.1 N.root (mem_insert_self _ _) (by omega)
  obtain ⟨y,f,hne⟩ := second_child e out
  obtain ⟨d,hd⟩ := visible_nonempty hN (head_node e)
  obtain ⟨z,hz⟩ := visible_nonempty hN (head_node f)
  obtain ⟨A,hA⟩ := bare_switch hN
  obtain ⟨B,hB,k,_⟩ := switch_at hN hA f
  have covered (i : ℤ) (hi : i ∈ N.leaves) : ReflTransGen (rel B) p i := by
    rcases two_options size h.la h.lb h.ne hi with rfl|rfl
    · exact .single (switch_keep hB h.pa (leaf_in hN h.la (head_nonroot hN h.pa)))
    exact .single (switch_keep hB h.pb (leaf_in hN h.lb (head_nonroot hN h.pb)))
  have back := split_lca hN hB (switch_keep hB e ix) k hne.symm
    (visible_switch hN hB hd) (visible_switch hN hB hz)
    (covered d (vis_leaf hN hd)) (covered z (vis_leaf hN hz))
  exact antisymm_reach hN (reach_lift hB.1 back) (root_reachable hN (tail_node h.pa))

lemma root_nodes (hN : N.Normal) (h : Ordinary N a b p) (hr : p = N.root) :
    N.nodes = insert p N.leaves := by
  ext x
  rw [mem_insert]
  constructor
  · intro hx
    rcases h.root_children hN hr hx with he|rfl|rfl
    · exact .inl he
    · exact .inr h.la
    exact .inr h.lb
  rintro (rfl|hx)
  · exact tail_node h.pa
  exact (mem_filter.mp hx).1

lemma root_arcs (hN : N.Normal) (h : Ordinary N a b p) (hr : p = N.root) (x y : ℤ) :
    rel N.arcs x y ↔ x = p ∧ (y = a ∨ y = b) := by
  constructor
  · intro e
    rcases h.root_children hN hr (tail_node e) with rfl|rfl|rfl
    · exact ⟨rfl,binary_children (tree_out hN h.pa (h.parent_tree hN)) h.pa h.pb h.ne e⟩
    · exact (no_leaf_edge h.la e).elim
    exact (no_leaf_edge h.lb e).elim
  rintro ⟨rfl,rfl|rfl⟩
  · exact h.pa
  exact h.pb

end Ordinary

lemma tiny_cherry_iso (hN : N.Normal) (hM : M.Normal) (h : N.Cherry a b)
    (j : M.Cherry a b) (he : N.leaves = M.leaves) (hs : N.leaves.card ≤ 2) :
    N.Isomorphic M := by
  obtain ⟨p,ea,eb⟩ := h.2.2.2
  obtain ⟨q,fa,fb⟩ := j.2.2.2
  have k : Ordinary N a b p := ⟨h.1,h.2.1,h.2.2.1,ea,eb⟩
  have l : Ordinary M a b q := ⟨j.1,j.2.1,j.2.2.1,fa,fb⟩
  have kr := k.tiny_root hN hs
  have lr := l.tiny_root hM (he ▸ hs)
  have hid : Set.BijOn (id : ℤ → ℤ) ↑N.leaves ↑M.leaves := by rw [he]; exact Set.bijOn_id _
  obtain ⟨f,hf,fix,hp⟩ := Restore.extend hid (fun hl => no_leaf_edge hl ea)
    (fun hl => no_leaf_edge hl fa)
  rw [←k.root_nodes hN kr,←l.root_nodes hM lr] at hf
  refine ⟨f,hf,fix,?_⟩
  intro x hx y hy
  rw [k.root_arcs hN kr,l.root_arcs hM lr,Restore.marked hf hx (tail_node ea) hp,
    Restore.marked hf hy (head_node ea) (show f a = a from fix a k.la),
    Restore.marked hf hy (head_node eb) (show f b = b from fix b k.lb)]

lemma cut_cherry (hN : N.Normal) (h : N.Cherry a b) (hbig : 2 < N.leaves.card) :
    ∃ p, Ordinary N a b p ∧ Cut N {p,b} b := by
  obtain ⟨p,ea,eb⟩ := h.2.2.2
  have k : Ordinary N a b p := ⟨h.1,h.2.1,h.2.2.1,ea,eb⟩
  have hr : p ≠ N.root := fun e =>
    hbig.not_ge ((card_le_card (k.root_labels hN e)).trans card_le_two)
  have hp : N.inDegree p = 1 :=
    ((hN.2.2.2.1 p (tail_node ea) hr).resolve_right
      (fun t => k.parent_tree hN (mem_filter.mpr ⟨tail_node ea,t.1⟩))).1
  have hd := tree_out hN ea (k.parent_tree hN)
  have ha : a ∉ ({p,b} : Finset ℤ) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|e)
    · exact no_leaf_edge k.la ea
    exact k.ne e
  have nb : b ∈ ({p,b} : Finset ℤ) := by simp
  have unique (x : ℤ) (hx : x ∉ ({p,b} : Finset ℤ)) (ex : rel N.arcs p x) : x = a :=
    (binary_children hd ea eb k.ne ex).resolve_right (fun e => hx (e ▸ nb))
  refine ⟨p,k,?_,?_,?_,?_⟩
  · simp [hr.symm,(head_nonroot hN eb).symm]
  · intro x hx
    have ne : x ≠ p := by rintro rfl; exact no_leaf_edge hx ea
    simp [ne]
  · intro x u hx eu hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨a,ha,ea⟩
    exact (hx (mem_insert.mpr (.inl (Restore.leaf_parent hN k.lb eb eu)))).elim
  · intro u y hu hy ey
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · cases unique y hy ey
      refine ⟨hp,leaf_in hN k.la (head_nonroot hN ea),?_,
        fun z hz ez => (unique z hz ez).symm,?_⟩
      · intro x ex hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact no_cycle hN ex .refl
        exact no_leaf_edge k.lb ex
      rintro ⟨w,_,ew⟩
      exact no_leaf_edge k.la ew
    exact (no_leaf_edge k.lb ey).elim

end NearStackProof
