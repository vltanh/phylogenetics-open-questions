module

public import ExplicitCover.RawDisplay

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover.Raw
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {B H T U : Network} {a b c x y : ℕ}

lemma fill_edge : (B.fill x H).E a b ↔
    (∃ v, B.E a v ∧ remap x H.root v = b) ∨ H.E a b := by
  simp [fill,E,arcRel]

lemma remap_ne (h : a ≠ x) : remap x y a = a := by simp [remap,h]

@[simp] lemma remap_same (x y : ℕ) : remap x y x = y := by simp [remap]

@[simp] lemma remap_id (x a : ℕ) : remap x x a = a := by by_cases h : a = x <;> simp [remap,h]

lemma fill_self_root (B H : Network) : B.fill H.root H = ⟨B.root,B.arcs ∪ H.arcs⟩ := by
  refine edge_ext (remap_id _ _) ?_
  intro u v
  rw [fill_edge]
  simp [E,arcRel]

lemma Link.above (h : B.Link x H) (ha : a ∈ B.nodes) (ne : a ≠ x) : a ∉ H.nodes :=
  fun hn => ne (h.apart _ ha hn)

lemma Link.outside (h : B.Link x H) (ha : a ∈ B.nodes) (ne : a ≠ x) :
    H.root ≠ a := fun e => h.above ha ne (e ▸ root_mem H)

lemma Link.not_tail (h : B.Link x H) (e : B.E a b) : a ≠ x := by
  rintro rfl
  exact outdeg_zero.mp (mem_leaf.mp h.hole).2 b e

lemma Link.free (h : B.Link x H) (e : B.E a b) : a ∉ H.nodes :=
  h.above e.left (h.not_tail e)

lemma Link.edge (h : B.Link x H) (ha : a ∈ H.nodes) :
    (B.fill x H).E a b ↔ H.E a b := by
  rw [fill_edge]
  exact or_iff_right (fun ⟨_,e,_⟩ => h.free e ha)

lemma Link.row (h : B.Link x H) (ha : a ∈ H.nodes) :
    (B.fill x H).children a = H.children a := by
  ext b; rw [mem_children,mem_children,h.edge ha]

lemma Link.other_row (h : B.Link x H) (ha : a ∈ B.nodes) (ne : a ≠ x) :
    (B.fill x H).children a = (B.children a).image (remap x H.root) := by
  ext b
  simp only [mem_children,fill_edge,mem_image]
  exact or_iff_left (fun e => h.above ha ne e.left)

lemma Link.remap_eq (h : B.Link x H) (ha : a ∈ B.nodes) :
    remap x H.root a = Equiv.swap x H.root a := by
  by_cases e : a = x
  · subst a; simp
  rw [remap_ne e,Equiv.swap_apply_of_ne_of_ne e (h.outside ha e).symm]

lemma Link.arity (h : B.Link x H) (ha : a ∈ B.nodes) (ne : a ≠ x) :
    (B.fill x H).outDegree a = B.outDegree a := by
  rw [outDegree,h.other_row ha ne]
  exact card_image_of_injOn fun b hb c hc he =>
    (Equiv.swap x H.root).injective ((h.remap_eq (mem_children.mp hb).right).symm.trans
      (he.trans (h.remap_eq (mem_children.mp hc).right)))

lemma Link.top_col (h : B.Link x H) (ha : a ∈ B.nodes) (ne : a ≠ x) :
    (B.fill x H).parents a = B.parents a := by
  ext b
  rw [mem_parents,mem_parents,fill_edge]
  constructor
  · rintro (⟨v,hv,he⟩|he)
    · by_cases e : v = x
      · subst v; rw [remap_same] at he
        exact (h.outside ha ne he).elim
      rw [remap_ne e] at he; exact he ▸ hv
    exact (h.above ha ne he.right).elim
  exact fun e => .inl ⟨_,e,remap_ne ne⟩

lemma Link.bottom_col (h : B.Link x H) (ha : a ∈ H.nodes) (ne : a ≠ H.root) :
    (B.fill x H).parents a = H.parents a := by
  ext b
  rw [mem_parents,mem_parents,fill_edge]
  refine or_iff_right ?_
  rintro ⟨v,hv,he⟩
  by_cases e : v = x
  · subst v; rw [remap_same] at he; exact ne he.symm
  rw [remap_ne e] at he
  subst v; exact h.above hv.right e ha

lemma Link.root_col (h : B.Link x H) (hc : H.Clean) :
    (B.fill x H).parents H.root = B.parents x := by
  ext b
  rw [mem_parents,mem_parents,fill_edge]
  constructor
  · rintro (⟨v,hv,he⟩|he)
    · by_cases e : v = x
      · exact e ▸ hv
      rw [remap_ne e] at he
      exact (h.outside hv.right e he.symm).elim
    exact (hc.root _ he).elim
  exact fun e => .inl ⟨_,e,remap_same _ _⟩

lemma Link.nodes (h : B.Link x H) :
    (B.fill x H).nodes = B.nodes.erase x ∪ H.nodes := by
  ext u
  rw [mem_union,mem_erase,mem_nodes]
  constructor
  · rintro (hr|⟨v,hv⟩|⟨v,hv⟩)
    · subst u; change _ ∨ remap x H.root B.root ∈ H.nodes
      by_cases e : B.root = x
      · right; rw [e,remap_same]; exact root_mem _
      left; change remap x H.root B.root ≠ x ∧ remap x H.root B.root ∈ B.nodes
      rw [remap_ne e]; exact ⟨e,root_mem _⟩
    · rcases fill_edge.mp hv with ⟨_,e,_⟩|e
      · exact .inl ⟨h.not_tail e,e.left⟩
      exact .inr e.left
    rcases fill_edge.mp hv with ⟨z,e,rfl⟩|e
    · by_cases he : z = x
      · subst z; rw [remap_same]; exact .inr (root_mem _)
      rw [remap_ne he]; exact .inl ⟨he,e.right⟩
    exact .inr e.right
  rintro (⟨ne,hn⟩|hn)
  · rw [← mem_nodes]
    rcases mem_nodes.mp hn with hr|⟨v,hv⟩|⟨v,hv⟩
    · subst u
      rw [show B.root = (B.fill x H).root from (remap_ne ne).symm]
      exact root_mem _
    · exact (show (B.fill x H).E _ _ from fill_edge.mpr (.inl ⟨_,hv,rfl⟩)).left
    exact (show (B.fill x H).E _ _ from fill_edge.mpr (.inl ⟨_,hv,remap_ne ne⟩)).right
  rw [← mem_nodes]
  rcases mem_nodes.mp hn with hr|⟨v,hv⟩|⟨v,hv⟩
  · subst u
    rcases mem_nodes.mp (mem_leaf.mp h.hole).1 with hx|⟨v,hv⟩|⟨v,hv⟩
    · rw [show H.root = (B.fill x H).root from by simp [fill,← hx]]
      exact root_mem _
    · exact (h.not_tail hv rfl).elim
    exact (show (B.fill x H).E _ _ from fill_edge.mpr (.inl ⟨_,hv,remap_same _ _⟩)).right
  · exact (show (B.fill x H).E _ _ from fill_edge.mpr (.inr hv)).left
  exact (show (B.fill x H).E _ _ from fill_edge.mpr (.inr hv)).right

end
end Network
end ExplicitCover.Raw
