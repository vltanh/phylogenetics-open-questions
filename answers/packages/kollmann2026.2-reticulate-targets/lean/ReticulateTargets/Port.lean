module

public import ReticulateTargets.Restrictions

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {B H T U : Network} {a b c x y : ℕ} {p : Pair} {e : Arc}

lemma Binary.pick_nodes (h : B.Binary) (p : Pair) : (B.pick p).nodes ⊆ B.nodes := by
  rcases B.pick_cases p with eq|⟨e,he⟩
  · rw [eq]
  exact (he.moves h).1.nodes_sub.trans (B.trim_below _).nodes

lemma Binary.reduce_nodes (h : B.Binary) (S : List Pair) : (B.reduce S).nodes ⊆ B.nodes := by
  induction S generalizing B with
  | nil => exact Subset.rfl
  | cons p S ih => exact (ih (h.pick p)).trans (h.pick_nodes p)

lemma Link.no_root (h : B.Link x H) (hb : B.Binary) (hh : H.Binary) :
    (B.fill x H).inDegree H.root ≠ 2 := by
  rw [inDegree,h.root_col hh.clean]
  have := hb.loose.leaf _ h.hole
  unfold inDegree at this
  omega

lemma Link.top_parent (h : B.Link x H) (hv : a ∈ B.leaves.erase x)
    (he : (B.fill x H).E b a) : B.E b a ∧ b ∉ H.nodes := by
  obtain ⟨ne,hl⟩ := mem_erase.mp hv
  exact h.top_edge (h.above (mem_leaf.mp hl).1 ne) he

lemma Link.bot_parent (h : B.Link x H) (hh : H.Binary) (hn : H.arcs ≠ ∅)
    (hv : a ∈ H.leaves) (he : (B.fill x H).E b a) : H.E b a := by
  have ne : a ≠ H.root := by
    intro e
    have eq := tip_of_root hh.rooted (e ▸ hv)
    exact hn (congrArg Network.arcs eq)
  have hm := mem_parents.mpr he
  rw [h.bottom_col (mem_leaf.mp hv).1 ne] at hm
  exact mem_parents.mp hm

lemma Link.action (h : B.Link x H) (hb : B.Binary) (hh : H.Binary) (hn : H.arcs ≠ ∅)
    (hp : (B.fill x H).PickAt p e) :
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
  · have vu := (h.bot_parent hh hn hs es).left
    have nu := (h.top_parent hf ef).2
    rcases alt with ⟨rfl,_⟩|⟨_,_,he,_⟩
    · exact (nu vu).elim
    exact (nu ((h.edge vu).mp he).right).elim
  · have uu := (h.bot_parent hh hn hf ef).left
    have nv := (h.top_parent hs es).2
    rcases alt with ⟨rfl,_⟩|⟨_,hi,he,_⟩
    · exact (nv uu).elim
    have ne : u ≠ H.root := fun e => h.no_root hb hh (e ▸ hi)
    have hm := mem_parents.mpr he
    rw [h.bottom_col uu ne] at hm
    exact (nv (mem_parents.mp hm).left).elim
  exact .inr ⟨hf,hs⟩

lemma Link.up_pick (h : B.Link x H) (hf : p.1 ∈ B.leaves.erase x)
    (hs : p.2 ∈ B.leaves.erase x) :
    (B.fill x H).PickAt p e ↔ B.PickAt p e := by
  obtain ⟨n₁,l₁⟩ := mem_erase.mp hf
  obtain ⟨n₂,l₂⟩ := mem_erase.mp hs
  have eq₁ := h.top_col (mem_leaf.mp l₁).1 n₁
  have eq₂ := h.top_col (mem_leaf.mp l₂).1 n₂
  have eq (u v) (hu : B.parents p.1 = {u}) :
      ((B.fill x H).inDegree u = 2 ∧ (B.fill x H).E v u) ↔
      (B.inDegree u = 2 ∧ B.E v u) := by
    have eu := (parents_unique.mp hu _).mpr rfl
    rw [inDegree,← mem_parents, h.top_col eu.left (h.not_tail eu),mem_parents]
    rfl
  constructor
  · rintro ⟨ne,_,_,u,v,hu,hv,alt⟩
    rw [eq₁] at hu
    rw [eq₂] at hv
    refine ⟨ne,l₁,l₂,u,v,hu,hv,alt.imp_right ?_⟩
    exact fun ⟨d,i,g,t⟩ => ⟨d,((eq u v hu).mp ⟨i,g⟩).1,((eq u v hu).mp ⟨i,g⟩).2,t⟩
  rintro ⟨ne,_,_,u,v,hu,hv,alt⟩
  refine ⟨ne,by rw [h.leaves]; exact mem_union_left _ hf,by rw [h.leaves]; exact mem_union_left _ hs,
    u,v,eq₁.trans hu,eq₂.trans hv,alt.imp_right ?_⟩
  exact fun ⟨d,i,g,t⟩ => ⟨d,((eq u v hu).mpr ⟨i,g⟩).1,((eq u v hu).mpr ⟨i,g⟩).2,t⟩

lemma Link.down_pick (h : B.Link x H) (hb : B.Binary) (hh : H.Binary)
    (hf : p.1 ∈ H.leaves) (hs : p.2 ∈ H.leaves) (ne : p.1 ≠ p.2) :
    (B.fill x H).PickAt p e ↔ H.PickAt p e := by
  have nt (a) (ha : a ∈ H.leaves) : a ≠ H.root := by
    intro eq
    have ht := congrArg Network.arcs (tip_of_root hh.rooted (eq ▸ ha))
    exact ne ((empty_root ht hf).symm.trans (empty_root ht hs))
  have eq₁ := h.bottom_col (mem_leaf.mp hf).1 (nt _ hf)
  have eq₂ := h.bottom_col (mem_leaf.mp hs).1 (nt _ hs)
  have eq (u v) (hu : H.parents p.1 = {u}) :
      ((B.fill x H).inDegree u = 2 ∧ (B.fill x H).E v u) ↔
      (H.inDegree u = 2 ∧ H.E v u) := by
    have eu := (parents_unique.mp hu _).mpr rfl
    by_cases eh : u = H.root
    · subst u; simp [h.no_root hb hh,hh.1]
    rw [inDegree,← mem_parents,h.bottom_col eu.left eh,mem_parents]
    rfl
  constructor
  · rintro ⟨_,_,_,u,v,hu,hv,alt⟩
    rw [eq₁] at hu
    rw [eq₂] at hv
    refine ⟨ne,hf,hs,u,v,hu,hv,alt.imp_right ?_⟩
    exact fun ⟨d,i,g,t⟩ => ⟨d,((eq u v hu).mp ⟨i,g⟩).1,((eq u v hu).mp ⟨i,g⟩).2,t⟩
  rintro ⟨_,_,_,u,v,hu,hv,alt⟩
  refine ⟨ne,by rw [h.leaves]; exact mem_union_right _ hf,by rw [h.leaves]; exact mem_union_right _ hs,
    u,v,eq₁.trans hu,eq₂.trans hv,alt.imp_right ?_⟩
  exact fun ⟨d,i,g,t⟩ => ⟨d,((eq u v hu).mpr ⟨i,g⟩).1,((eq u v hu).mpr ⟨i,g⟩).2,t⟩

end
end Network
end ReticulateTargets
