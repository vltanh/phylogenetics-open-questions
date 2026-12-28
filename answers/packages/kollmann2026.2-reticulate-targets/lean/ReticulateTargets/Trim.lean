module

public import ReticulateTargets.Loose

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M P : Network} {u v w x y z : ℕ}

lemma Below.edge (h : N.Below M) (e : N.E x y) : M.E x y := h.2 e

lemma Below.nodes (h : N.Below M) : N.nodes ⊆ M.nodes := by
  intro x hx
  rcases mem_nodes.mp hx with he|⟨u,hu⟩|⟨u,hu⟩
  · rw [he,h.1]; exact root_mem _
  · exact (h.edge hu).left
  exact (h.edge hu).right

lemma Below.in_le (h : N.Below M) (x : ℕ) : N.inDegree x ≤ M.inDegree x :=
  card_le_card (fun _ hu => mem_parents.mpr (h.edge (mem_parents.mp hu)))

lemma Below.out_le (h : N.Below M) (x : ℕ) : N.outDegree x ≤ M.outDegree x :=
  card_le_card (fun _ hu => mem_children.mpr (h.edge (mem_children.mp hu)))

lemma Below.ret (h : N.Below M) (hm : M.Binary) :
    N.reticulations ⊆ M.reticulations := by
  intro x hx
  obtain ⟨hn,he⟩ := mem_ret.mp hx
  have := (h.in_le x)
  have := hm.degrees (h.nodes hn)
  exact mem_ret.mpr ⟨h.nodes hn,by omega⟩

lemma Below.clean (h : N.Below M) (hm : M.Clean) : N.Clean := by
  constructor
  · intro v hv
    have := h.edge hv
    rw [h.1] at this
    exact hm.root v this
  intro v hv
  exact hm.acyc v (TransGen.mono (show N.E ≤ M.E from fun _ _ => h.edge) v v hv)

lemma Below.loose (h : N.Below M) (hm : M.Binary) (hc : N.Rooted)
    (hl : N.leaves ⊆ M.leaves) : N.Loose := by
  refine ⟨hc,?_,fun x hx => (h.in_le x).trans (hm.loose.leaf _ (hl hx))⟩
  intro x hx
  obtain ⟨ho,hi⟩ := hm.loose.deg _ (h.nodes hx)
  exact ⟨(h.out_le _).trans ho, (Nat.add_le_add (h.in_le x) (h.out_le x)).trans hi⟩

lemma trim_below (N : Network) (p : Arc) : (N.trim p).Below N := ⟨rfl,erase_subset _ _⟩

@[simp] lemma trim_edge :
    (N.trim (x,y)).E u v ↔ ¬(u = x ∧ v = y) ∧ N.E u v := by
  simp [trim, E, arcRel]

lemma trim_others (h : x ≠ u) : (N.trim (x,y)).children u = N.children u := by
  ext v; simp [Ne.symm h]

lemma trim_sources (h : y ≠ v) : (N.trim (x,y)).parents v = N.parents v := by
  ext u; simp [Ne.symm h]

lemma trim_row (N : Network) (x y : ℕ) :
    (N.trim (x,y)).children x = (N.children x).erase y := by
  ext v; simp

lemma trim_col (N : Network) (x y : ℕ) :
    (N.trim (x,y)).parents y = (N.parents y).erase x := by
  ext u; simp

lemma trim_rooted (h : N.Binary) (he : N.E x y)
    (hy : y ∈ N.leaves ∨ N.inDegree y = 2) : (N.trim (x,y)).Rooted := by
  apply ((N.trim_below _).clean h.clean).rooted
  intro v hv ne
  obtain ⟨u,hu⟩ := h.parent ((N.trim_below _).nodes hv) ne
  by_cases ev : v = y
  · subst v
    rcases hy with hl|hd
    · rcases mem_nodes.mp hv with er|⟨w,hw⟩|⟨w,hw⟩
      · contradiction
      · exact (outdeg_zero.mp (mem_leaf.mp hl).2 _ (trim_edge.mp hw).2).elim
      exact ⟨w,hw⟩
    have hp : 0 < ((N.parents y).erase x).card := by
      rw [card_erase_of_mem (mem_parents.mpr he)]
      change 0 < N.inDegree y - 1
      omega
    obtain ⟨w,hw⟩ := card_pos.mp hp
    exact ⟨w,mem_parents.mp (by rw [trim_col]; exact hw)⟩
  exact ⟨u,trim_edge.mpr ⟨fun e => ev e.2,hu⟩⟩

lemma trim_leaf_sub (h : N.outDegree x = 2) : (N.trim (x,y)).leaves ⊆ N.leaves := by
  intro v hv
  obtain ⟨hn,ho⟩ := mem_leaf.mp hv
  refine mem_leaf.mpr ⟨(N.trim_below _).nodes hn,?_⟩
  by_cases e : x = v
  · subst v
    rw [outDegree,trim_row] at ho
    rw [card_erase_eq_ite] at ho
    split at ho
    all_goals unfold outDegree at h; omega
  rw [outDegree,trim_others e] at ho
  exact ho

lemma trim_leaf_keep (h : v ∈ N.leaves) (he : y ≠ v) :
    v ∈ (N.trim (x,y)).leaves := by
  obtain ⟨hn,ho⟩ := mem_leaf.mp h
  refine mem_leaf.mpr ⟨?_,Nat.eq_zero_of_le_zero (by rw [← ho]; exact (N.trim_below _).out_le _)⟩
  rcases mem_nodes.mp hn with er|⟨w,hw⟩|⟨w,hw⟩
  · subst v; exact root_mem _
  · exact (outdeg_zero.mp ho _ hw).elim
  exact (show (N.trim (x,y)).E w v from trim_edge.mpr ⟨fun e => he e.2.symm,hw⟩).right

lemma trim_leaf_drop (h : N.Binary) (he : N.E x y) (hy : y ∈ N.leaves) :
    y ∉ (N.trim (x,y)).nodes := by
  have ne : y ≠ N.root := by rintro e; exact h.clean.root _ (e ▸ he)
  have hu := parent_of_one (h.one_leaf_parent hy ne) he
  intro hv
  rcases mem_nodes.mp hv with er|⟨w,hw⟩|⟨w,hw⟩
  · exact ne er
  · exact (outdeg_zero.mp (mem_leaf.mp hy).2 _ (trim_edge.mp hw).2).elim
  obtain ⟨hn,he⟩ := trim_edge.mp hw
  exact hn ⟨(parents_unique.mp hu w).mp he,rfl⟩

end
end Network
end ReticulateTargets
