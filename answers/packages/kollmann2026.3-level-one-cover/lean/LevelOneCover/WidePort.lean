module

public import LevelOneCover.WideLink

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool}

lemma Link.limit (h : B.Link x H) (hb : B.Phylo) (hh : H.Phylo) :
    (B.fill x H).inDegree H.root ≤ 1 := by
  rw [inDegree,h.root_col hh.toClean]
  exact hb.unit h.hole

lemma Link.under_parent (h : B.Link x H) (hh : H.Phylo) (hn : H.arcs ≠ ∅)
    (hv : a ∈ H.leaves) (he : (B.fill x H).E v a) : H.E v a := by
  have ne : a ≠ H.root := by
    intro e
    have eq := tip_of_root hh.toRooted (e ▸ hv)
    exact hn (congrArg Network.arcs eq)
  have hm := mem_parents.mpr he
  rw [h.bottom_col (mem_leaf.mp hv).1 ne] at hm
  exact mem_parents.mp hm

lemma Link.classify (h : B.Link x H) (hb : B.Phylo) (hh : H.Phylo) (hn : H.arcs ≠ ∅)
    (hp : Slot b (B.fill x H) p e) :
    (p.1 ∈ B.leaves.erase x ∧ p.2 ∈ B.leaves.erase x) ∨
    (p.1 ∈ H.leaves ∧ p.2 ∈ H.leaves) := by
  have hf := hp.first
  have hs := hp.second
  rw [h.leaves,mem_union] at hf hs
  obtain ⟨u,v,hu,hv,alt⟩ := hp.bases
  have ef := (parents_unique.mp hu _).mpr rfl
  have es := (parents_unique.mp hv _).mpr rfl
  rcases hf with hf|hf <;> rcases hs with hs|hs
  · exact .inl ⟨hf,hs⟩
  · have vu := (h.under_parent hh hn hs es).left
    have nu := (h.top_parent hf ef).2
    rcases alt with ⟨rfl,_⟩|⟨_,_,he,_⟩
    · exact (nu vu).elim
    exact (nu ((h.edge vu).mp he).right).elim
  · have uu := (h.under_parent hh hn hf ef).left
    have nv := (h.top_parent hs es).2
    rcases alt with ⟨rfl,_⟩|⟨_,hi,he,_⟩
    · exact (nv uu).elim
    have ne : u ≠ H.root := fun e => by have := h.limit hb hh;rw [e] at hi;omega
    have hm := mem_parents.mpr he
    rw [h.bottom_col uu ne] at hm
    exact (nv (mem_parents.mp hm).left).elim
  exact .inr ⟨hf,hs⟩

lemma Link.upper_slot (h : B.Link x H) (hb : B.Phylo) (hf : p.1 ∈ B.leaves.erase x)
    (hs : p.2 ∈ B.leaves.erase x) :
    Slot b (B.fill x H) p e ↔ Slot b B p e := by
  obtain ⟨n₁,l₁⟩ := mem_erase.mp hf
  obtain ⟨n₂,l₂⟩ := mem_erase.mp hs
  have eq₁ := h.top_col (mem_leaf.mp l₁).1 n₁
  have eq₂ := h.top_col (mem_leaf.mp l₂).1 n₂
  have eq (u v) (hu : B.parents p.1 = {u}) :
      ((B.fill x H).inDegree u = B.inDegree u ∧ ((B.fill x H).E v u ↔ B.E v u) ∧
      (B.fill x H).root = B.root) := by
    have eu := (parents_unique.mp hu _).mpr rfl
    have nr : B.root ≠ x := by
      intro r
      have n := eu.left
      rw [hb.root_tip ((show B.root = x from r).symm ▸ (mem_leaf.mp h.hole).2),mem_singleton] at n
      exact h.not_tail eu (n.trans r)
    rw [inDegree,inDegree,← mem_parents,← mem_parents,h.top_col eu.left (h.not_tail eu)]
    exact ⟨rfl,Iff.rfl,remap_ne nr⟩
  constructor
  · rintro ⟨ne,_,_,u,v,hu,hv,alt⟩
    rw [eq₁] at hu
    rw [eq₂] at hv
    obtain ⟨i,j,r⟩ := eq u v hu
    rw [i,j,r] at alt
    exact ⟨ne,l₁,l₂,u,v,hu,hv,alt⟩
  rintro ⟨ne,_,_,u,v,hu,hv,alt⟩
  obtain ⟨i,j,r⟩ := eq u v hu
  refine ⟨ne,by rw [h.leaves]; exact mem_union_left _ hf,
    by rw [h.leaves]; exact mem_union_left _ hs,u,v,eq₁.trans hu,eq₂.trans hv,?_⟩
  rwa [i,j,r]

def Inside (b : Bool) (B : Network) (x : ℕ) (H : Network) :=
  b = true ∨ B.root ≠ x ∨ H.OneParent

lemma Link.lower_slot (h : B.Link x H) (hb : B.Phylo) (hh : H.Phylo) (r : Inside b B x H)
    (hf : p.1 ∈ H.leaves) (hs : p.2 ∈ H.leaves) (ne : p.1 ≠ p.2) :
    Slot b (B.fill x H) p e ↔ Slot true H p e := by
  have nt (a) (ha : a ∈ H.leaves) : a ≠ H.root := by
    intro eq
    have ht := congrArg Network.arcs (tip_of_root hh.toRooted (eq ▸ ha))
    exact ne ((empty_root ht hf).symm.trans (empty_root ht hs))
  have eq₁ := h.bottom_col (mem_leaf.mp hf).1 (nt _ hf)
  have eq₂ := h.bottom_col (mem_leaf.mp hs).1 (nt _ hs)
  have eq (u v) (hu : H.parents p.1 = {u}) :
      (2 ≤ (B.fill x H).inDegree u ∧ (B.fill x H).E v u) ↔
      (2 ≤ H.inDegree u ∧ H.E v u) := by
    have eu := (parents_unique.mp hu _).mpr rfl
    by_cases eh : u = H.root
    · subst u
      have := h.limit hb hh
      rw [show H.inDegree H.root = 0 from indeg_zero.mpr hh.root]
      omega
    rw [inDegree,← mem_parents,h.bottom_col eu.left eh,mem_parents]
    rfl
  constructor
  · rintro ⟨_,_,_,u,v,hu,hv,alt⟩
    rw [eq₁] at hu
    rw [eq₂] at hv
    refine ⟨ne,hf,hs,u,v,hu,hv,alt.imp_right ?_⟩
    exact fun ⟨d,i,g,_,t⟩ =>
      ⟨d,((eq u v hu).mp ⟨i,g⟩).1,((eq u v hu).mp ⟨i,g⟩).2,.inl rfl,t⟩
  rintro ⟨_,_,_,u,v,hu,hv,alt⟩
  refine ⟨ne,by rw [h.leaves]; exact mem_union_right _ hf,
    by rw [h.leaves]; exact mem_union_right _ hs,u,v,eq₁.trans hu,eq₂.trans hv,alt.imp_right ?_⟩
  rintro ⟨d,i,g,_,t⟩
  refine ⟨d,((eq u v hu).mpr ⟨i,g⟩).1,((eq u v hu).mpr ⟨i,g⟩).2,?_,t⟩
  rcases r with f|f|f
  · exact .inl f
  · exact .inr (fun a => h.above (root_mem _) f ((a.trans (remap_ne f)) ▸ g.left))
  have := f.bound u
  omega

end
end Network
end LevelOneCover
