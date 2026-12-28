module

public import ReticulateTargets.Main

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H P T : Network} {x y z u v w a b r : ℕ}


lemma two_choices (h : N.Binary) (a : N.E v x) (b : N.E v y) (q : x ≠ y)
    (e : N.E v w) : w = x ∨ w = y := by
  have t := mem_children.mpr e
  simpa [pair_children h a b q] using t

lemma two_sources (h : N.Binary) (a : N.E x v) (b : N.E y v) (q : x ≠ y)
    (e : N.E w v) : w = x ∨ w = y := by
  have p : N.parents v = {x,y} := by
    apply Eq.symm
    refine eq_of_subset_of_card_le (insert_subset (mem_parents.mpr a)
      (singleton_subset_iff.mpr (mem_parents.mpr b))) ?_
    have le : N.inDegree v ≤ 2 := by have := h.degrees e.right; omega
    simpa [q,inDegree] using le
  simpa [p] using mem_parents.mpr e

/-- Delete the second leaf without cutting an incoming hybrid arc. -/
structure Sprout (N : Network) (v y r : ℕ) : Prop where
  binary : N.Binary
  arm : N.E v r
  stem : N.E v y
  leaf : y ∈ N.leaves
  diff : y ≠ r
  fringe : ∀ w, N.E r w → w ∈ N.leaves

namespace Sprout

variable (h : N.Sprout v y r)
include h

lemma degree : N.outDegree v = 2 :=
  out_two.mpr ⟨y,r,h.diff,pair_children h.binary h.stem h.arm h.diff⟩

lemma tree : v ∉ N.reticulations := by
  intro t
  have := ret_degree h.binary t
  have := h.degree
  omega

lemma down (f : N.Reaches v z) : z = v ∨ z = r ∨ z ∈ N.leaves := by
  rcases f.cases_head with e|⟨a,e,p⟩
  · exact .inl e.symm
  rcases two_choices h.binary h.stem h.arm h.diff e with eq|eq
  · subst a
    exact .inr (.inr ((leaf_stop h.leaf p) ▸ h.leaf))
  subst a
  rcases p.cases_head with e'|⟨b,e',q⟩
  · exact .inr (.inl e'.symm)
  exact .inr (.inr ((leaf_stop (h.fringe b e') q) ▸ h.fringe b e'))

lemma nonroot (hi : ¬LevelOne N) : v ≠ N.root := by
  intro eq
  have uniq : ∀ z ∈ N.reticulations, z = r := by
    intro z hz
    rcases h.down (eq.symm ▸ h.binary.reachable (mem_ret.mp hz).1) with eq|eq|l
    · exact (h.tree (eq ▸ hz)).elim
    · exact eq
    exact (leaf_not_ret h.binary l hz).elim
  exact hi (one_hybrid_level h.binary fun x a y b => (uniq x a).trans (uniq y b).symm)

lemma col (hi : ¬LevelOne N) : N.inDegree v = 1 := by
  have := h.binary.degree h.stem.left (h.nonroot hi)
  have := h.degree
  omega

lemma clear (atom : N.Atom) (hi : ¬LevelOne N) (f : N.E u v) : ¬N.E u r := by
  intro g
  have uv := h.binary.clean.ne f
  have vr := h.binary.clean.ne h.arm
  have reach (z : ℕ) (p : N.Reaches u z) : z = u ∨ z = v ∨ z = r ∨ z ∈ N.leaves := by
    rcases p.cases_head with eq|⟨a,e,q⟩
    · exact .inl eq.symm
    rcases two_choices h.binary f g vr e with eq|eq
    · subst a; exact .inr (h.down q)
    subst a
    exact .inr (h.down (.head h.arm q))
  have du : N.outDegree u = 2 :=
    out_two.mpr ⟨v,r,vr,pair_children h.binary f g vr⟩
  have iu : N.inDegree u ≠ 2 := by have := h.binary.degrees f.left; omega
  have root : u = N.root := by
    by_contra ne
    obtain ⟨w,wu⟩ := h.binary.parent f.left ne
    refine f.not_leaf (atom _ ((bridge_iff h.binary wu).mpr ?_))
    intro a b e ha hb
    rcases reach b hb with eq|eq|eq|l
    · subst b
      have d := h.binary.degree f.left ne
      exact Prod.ext ((parents_unique.mp (parent_of_one (by omega) wu) a).mp e) rfl
    · subst b
      exact (ha (by rw [(parents_unique.mp (parent_of_one (h.col hi) f) a).mp e])).elim
    · subst b
      rcases two_sources h.binary g h.arm uv e with q|q
      · subst a; exact (ha .refl).elim
      subst a; exact (ha f.desc).elim
    rcases hb.cases_tail with eq|⟨c,k,t⟩
    · exact (f.not_leaf (eq.symm ▸ l)).elim
    have eq := (parents_unique.mp (t.leaf_column h.binary l) a).mp e
    exact (ha (eq.symm ▸ k)).elim
  have uniq : ∀ z ∈ N.reticulations, z = r := by
    intro z hz
    rcases reach z (root.symm ▸ h.binary.reachable (mem_ret.mp hz).1) with eq|eq|eq|l
    · subst z; exact (iu (mem_ret.mp hz).2).elim
    · exact (h.tree (eq ▸ hz)).elim
    · exact eq
    exact (leaf_not_ret h.binary l hz).elim
  exact hi (one_hybrid_level h.binary fun x a y b => (uniq x a).trans (uniq y b).symm)

end Sprout

lemma PickAt.sprout {p : Pair} {e : Arc} (k : N.PickAt p e) (b : N.Binary) :
    ∃ v r, N.Sprout v p.2 r := by
  obtain ⟨u,v,hu,hv,k'⟩ := k.bases
  have x := (parents_unique.mp hu u).mpr rfl
  have y := (parents_unique.mp hv v).mpr rfl
  rcases k' with ⟨rfl,_⟩|⟨_,d,g,_⟩
  · exact ⟨_,_,b,x,y,k.second,k.ne.symm,fun w t => (t.not_leaf k.first).elim⟩
  have eq := child_of_one (ret_degree b (mem_ret.mpr ⟨x.left,d⟩)) x
  refine ⟨_,_,b,g,y,k.second,fun e => x.not_leaf (e ▸ k.second),?_⟩
  intro w t
  rw [(children_unique.mp eq w).mp t]
  exact k.first

end
end Network
end ReticulateTargets
