module

public import HybridIndegree.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite acyclic parent graphs and their rooted covariance model

Vertices are topologically ordered. The zero vertex is the observed root.
The weight of an arc into a vertex with more than one parent is zero.
-/

namespace HybridIndegree

open Finset

variable {n : ℕ} (N : Network n)

namespace Network

lemma parent_ne_root {p v : Vertex n} (hp : p ∈ N.parents v) : v ≠ 0 := by
  intro hv
  simpa [hv, N.rootParents] using hp

lemma ancestor_le {a b : Vertex n} (h : N.Ancestor a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail hab hbc ih => exact le_trans ih (le_of_lt (N.earlier _ _ hbc))

lemma ancestor_of_parent {a b : Vertex n} (h : a ∈ N.parents b) :
    N.Ancestor a b := .tail .refl h

lemma normalPath_ancestor {a b : Vertex n} (h : N.NormalPath a b) :
    N.Ancestor a b := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih => exact .tail ih (by simp [hbc])

lemma normalPath_end_normal {a b : Vertex n} (h : N.NormalPath a b) (hne : a ≠ b) :
    N.Normal b := by
  obtain hab | ⟨p, _, hp⟩ := h.cases_tail
  · exact (hne hab.symm).elim
  · simp [Normal, hp]

lemma ancestor_normal_end {a b p : Vertex n} (hb : N.parents b = {p})
    (hab : N.Ancestor a b) : a = b ∨ N.Ancestor a p := by
  obtain h | ⟨q, haq, hqb⟩ := hab.cases_tail
  · exact Or.inl h.symm
  · have hqp : q = p := by simpa [hb] using hqb
    exact Or.inr (hqp ▸ haq)

lemma normalPath_ancestor_cases {a x z : Vertex n} (h : N.NormalPath a x)
    (hz : N.Ancestor z x) : N.Ancestor z a ∨ N.NormalPath a z := by
  induction h generalizing z with
  | refl => exact Or.inl hz
  | @tail b c hab hbc ih =>
    obtain hzc | hzb := N.ancestor_normal_end hbc hz
    · subst z
      exact Or.inr (.tail hab hbc)
    · exact ih hzb

lemma normalPath_incomparable {a b x : Vertex n} (h : N.NormalPath a x)
    (hba : ¬N.Ancestor b a) (hab : ¬N.Ancestor a b) : ¬N.Ancestor b x := by
  intro hbx
  obtain h' | h' := N.normalPath_ancestor_cases h hbx
  · exact hba h'
  · exact hab (N.normalPath_ancestor h')

lemma hybrid_not_ancestor_witness {h p x : Vertex n} (hh : N.Hybrid h)
    (hp : p ∈ N.parents h) (hx : N.NormalPath p x) : ¬N.Ancestor h x := by
  intro hhx
  obtain hhp | hph := N.normalPath_ancestor_cases hx hhx
  · exact (not_le_of_gt (N.earlier h p hp)) (N.ancestor_le hhp)
  · have hne : p ≠ h := ne_of_lt (N.earlier h p hp)
    have hc := N.normalPath_end_normal hph hne
    simp only [Hybrid, Normal] at hh hc
    omega

end Network

namespace NormalNetwork

variable (G : NormalNetwork n)

lemma exists_normal_witness (v : Vertex n) :
    ∃ x, x ∈ G.observed ∧ G.toNetwork.NormalPath v x := by
  refine (measure (fun v : Vertex n => n + 1 - v.val)).wf.induction
    (C := fun v => ∃ x, x ∈ G.observed ∧ G.toNetwork.NormalPath v x) v ?_
  intro v ih
  by_cases hv : v ∈ G.observed
  · exact ⟨v, hv, .refl⟩
  · obtain ⟨c, hc⟩ := G.treeChild v hv
    have hvc : v < c := G.earlier c v (by simp [hc])
    have hmeasure : n + 1 - c.val < n + 1 - v.val := by
      have := c.isLt
      have := v.isLt
      change v.val < c.val at hvc
      omega
    obtain ⟨x, hx, hcx⟩ := ih c hmeasure
    exact ⟨x, hx, hcx.head hc⟩

noncomputable def witness (v : Vertex n) : Vertex n :=
  Classical.choose (G.exists_normal_witness v)

lemma witness_observed (v : Vertex n) : G.witness v ∈ G.observed :=
  (Classical.choose_spec (G.exists_normal_witness v)).1

lemma witness_path (v : Vertex n) : G.toNetwork.NormalPath v (G.witness v) :=
  (Classical.choose_spec (G.exists_normal_witness v)).2

lemma normal_fork_or_hybrid_child {v : Vertex n}
    (hv : (G.parents v).card = 1) (hobs : v ∉ G.observed) :
    (∃ a b, a ≠ b ∧ G.parents a = {v} ∧ G.parents b = {v}) ∨
    (∃ h, v ∈ G.parents h ∧ 2 ≤ (G.parents h).card) := by
  obtain ⟨a, ha⟩ := G.treeChild v hobs
  obtain ⟨b, c, hbc, hb, hc⟩ := G.notUnary v hv hobs
  have hex : ∃ d, d ≠ a ∧ v ∈ G.parents d := by
    by_cases hba : b = a
    · exact ⟨c, by simpa [hba] using hbc.symm, hc⟩
    · exact ⟨b, hba, hb⟩
  obtain ⟨d, hda, hd⟩ := hex
  by_cases hcard : (G.parents d).card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hvp : v = p := by simpa [hp] using hd
    exact Or.inl ⟨a, d, hda.symm, ha, by simpa [← hvp] using hp⟩
  · have hpos : 0 < (G.parents d).card := Finset.card_pos.mpr ⟨v, hd⟩
    exact Or.inr ⟨d, hd, by omega⟩

end NormalNetwork

namespace ParentLaw

variable (A : ParentLaw N)

lemma singleton {p v : Vertex n} (h : N.parents v = {p}) : A.probability v p = 1 := by
  have hv := N.parent_ne_root (p := p) (v := v) (by simp [h])
  simpa [h] using A.normalized v hv

end ParentLaw

end HybridIndegree
