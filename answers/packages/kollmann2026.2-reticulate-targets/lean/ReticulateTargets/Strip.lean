module

public import ReticulateTargets.Expand

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H P T : Network} {x y z u v w a b r : ℕ}


def strip (N : Network) (v y r : ℕ) := (N.trim (v,y)).splice v r

namespace Sprout
variable (h : N.Sprout v y r)
include h

lemma part : N.Part (N.trim (v,y)) :=
  ⟨trim_below ..,trim_rooted h.binary h.stem (.inl h.leaf),trim_leaf_sub h.degree⟩

lemma unary (hi : ¬LevelOne N) : (N.trim (v,y)).Can v r := by
  refine ⟨?_,.inr ?_⟩
  · rw [trim_row,pair_children h.binary h.stem h.arm h.diff]
    simp [h.diff]
  rw [inDegree,trim_sources (h.binary.clean.ne h.stem).symm]
  exact h.col hi

lemma retreat (hi : ¬LevelOne N) (d : (N.strip v y r).Display M) : N.Display M := by
  obtain ⟨a,e⟩ := h.binary.parent h.arm.left (h.nonroot hi)
  exact h.part.back_display ((h.unary hi).back_display h.part.reach
    (trim_edge.mpr ⟨fun t => h.binary.clean.ne e t.1,e⟩) d)

lemma fix_out (a : N.Atom) (hi : ¬LevelOne N) (ne : w ≠ v) :
    (N.strip v y r).outDegree w = N.outDegree w := by
  rw [strip,outDegree,splice_children ne,trim_others ne.symm]
  apply card_image_of_injOn
  intro i mi j mj eq
  have f := mem_children.mp mi
  have g := mem_children.mp mj
  unfold remap at eq
  split_ifs at eq
  · subst i j; rfl
  · subst i j; exact (h.clear a hi f g).elim
  · subst j i; exact (h.clear a hi g f).elim
  exact eq

lemma fix_in (a : N.Atom) (hi : ¬LevelOne N) (wv : w ≠ v) (wy : w ≠ y) :
    (N.strip v y r).inDegree w = N.inDegree w := by
  have t := h.unary hi
  have vr := h.binary.clean.ne h.arm
  have vy := h.binary.clean.ne h.stem
  rw [strip,inDegree,splice_parents vr t wv,trim_sources wy.symm,trim_sources vy.symm]
  by_cases eq : w = r
  · subst w
    obtain ⟨u,f⟩ := h.binary.parent h.arm.left (h.nonroot hi)
    have nu := h.binary.clean.ne f
    have nf := h.clear a hi f
    rw [ite_eq_left rfl,parent_of_one (h.col hi) f]
    have e : v ∉ (N.parents r).erase v ∪ {u} := by simp [nu.symm]
    rw [erase_eq_of_notMem e,union_comm,singleton_union,card_insert_of_notMem,
      card_erase_of_mem (mem_parents.mpr h.arm)]
    · have pos := in_pos h.arm
      unfold inDegree at *
      omega
    simp [nf]
  rw [ite_eq_right eq];rfl

lemma binary_strip (a : N.Atom) (hi : ¬LevelOne N) : (N.strip v y r).Binary := by
  have c := h.unary hi
  have z : N.Display (N.strip v y r) := by
    refine ⟨?_,_,h.part,.single (c.step h.part.reach)⟩
    intro w t e
    obtain ⟨wv,m⟩ := mem_erase.mp (c.nodes_sub h.part.reach.toClean e.edge.left)
    have wy : w ≠ y := fun eq => trim_leaf_drop h.binary h.stem h.leaf (eq ▸ m)
    have out : (N.strip v y r).outDegree w = 1 := out_one.mpr ⟨t,e.out⟩
    rw [h.fix_out a hi wv] at out
    rcases e.incoming with eq|d
    · have er : w = N.root := by
        simpa [strip,splice,remap,trim,(h.nonroot hi).symm] using eq
      rw [er] at out
      have := h.binary.root_degree
      omega
    rw [h.fix_in a hi wv wy] at d
    exact h.binary.no_unary w ⟨d,out⟩
  exact z.binary h.binary

lemma keep_hybrid (a : N.Atom) (hi : ¬LevelOne N) (hz : z ∈ N.reticulations) :
    z ∈ (N.strip v y r).reticulations := by
  have zv : z ≠ v := fun eq => h.tree (eq ▸ hz)
  have zy : z ≠ y := fun eq => leaf_not_ret h.binary h.leaf (eq ▸ hz)
  have deg : (N.strip v y r).inDegree z = 2 :=
    (h.fix_in a hi zv zy).trans (mem_ret.mp hz).2
  obtain ⟨x,w,_,p⟩ := in_two.mp deg
  exact mem_ret.mpr ⟨(show (N.strip v y r).E x z from mem_parents.mp (by simp [p])).right,deg⟩

lemma smaller (hi : ¬LevelOne N) : (N.strip v y r).nodes.card < N.nodes.card :=
  ((h.unary hi).nodes_lt h.part.reach).trans_le (card_le_card h.part.below.nodes)

end Sprout

end
end Network
end ReticulateTargets
