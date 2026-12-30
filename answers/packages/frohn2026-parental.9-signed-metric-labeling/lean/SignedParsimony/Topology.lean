module

public import SignedParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {u v w h k : ℕ}

@[simp] lemma parent_iff : u ∈ N.parents v ↔ (u,v) ∈ N.arcs := by
  simp [Network.parents,mem_image]

@[simp] lemma child_iff : v ∈ N.children u ↔ (u,v) ∈ N.arcs := by
  simp [Network.children,mem_image]

lemma source_in (e : (u,v) ∈ N.arcs) : u ∈ N.nodes :=
  mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(u,v),e,rfl⟩))

lemma target_in (e : (u,v) ∈ N.arcs) : v ∈ N.nodes :=
  mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(u,v),e,rfl⟩))

@[simp] lemma root_in (N : Network) : N.root ∈ N.nodes := mem_insert_self ..

lemma source_internal (e : (u,v) ∈ N.arcs) : u ∉ N.leaves := by
  intro h
  have hl := (mem_filter.mp h).2
  have ho : 0 < (N.children u).card := card_pos.mpr ⟨v,child_iff.mpr e⟩
  exact ho.ne' hl

lemma root_zero (b : N.Binary) : N.parents N.root = ∅ := card_eq_zero.mp b.1

lemma target_ne (b : N.Binary) (e : (u,v) ∈ N.arcs) : v ≠ N.root := by
  intro he
  have hm := parent_iff.mpr e
  rw [he,root_zero b] at hm
  exact notMem_empty _ hm

lemma arc_ne (b : N.Binary) (e : (u,v) ∈ N.arcs) : u ≠ v := by
  rintro rfl
  exact b.2.2.1 _ (.single e)

lemma asymmetric (b : N.Binary) (e : (u,v) ∈ N.arcs) : (v,u) ∉ N.arcs :=
  fun f => b.2.2.1 u (.tail (.single e) f)

lemma not_retic_root (b : N.Binary) : N.root ∉ N.reticulations := by
  intro h
  exact (show 0 ≠ (2 : ℕ) from by decide) (b.1.symm.trans (mem_filter.mp h).2)

lemma retic_ne (b : N.Binary) (hh : h ∈ N.reticulations) : h ≠ N.root :=
  fun t => not_retic_root b (t ▸ hh)

lemma retic_degree (b : N.Binary) (hh : h ∈ N.reticulations) : N.outDegree h = 1 := by
  obtain ⟨hv,hin⟩ := mem_filter.mp hh
  exact ((b.2.2.2 h hv (retic_ne b hh)).resolve_left fun p =>
    (show 1 ≠ (2 : ℕ) from by decide) (p.1.symm.trans hin)).2

lemma retic_internal (b : N.Binary) (hh : h ∈ N.reticulations) : h ∉ N.leaves := by
  intro h'
  exact Nat.one_ne_zero ((retic_degree b hh).symm.trans (mem_filter.mp h').2)

lemma singleton_parent (b : N.Binary) (hv : v ∈ N.nodes)
    (hr : v ≠ N.root) (hn : v ∉ N.reticulations) :
    ∃ u, N.parents v = {u} := by
  apply card_eq_one.mp
  exact ((b.2.2.2 _ hv hr).resolve_right fun h =>
    hn (mem_filter.mpr ⟨hv,h.1⟩)).1

lemma tree_parent (b : N.Binary) (e : treeArc N u v) : N.parents v = {u} := by
  obtain ⟨w,hw⟩ := singleton_parent b (target_in e.1) (target_ne b e.1) e.2
  have h := parent_iff.mpr e.1
  rw [hw,mem_singleton] at h
  exact h.symm ▸ hw

lemma unique_previous (b : N.Binary) (e : treeArc N u v) (f : (w,v) ∈ N.arcs) : w = u :=
  mem_singleton.mp (tree_parent b e ▸ parent_iff.mpr f : w ∈ ({u} : Finset ℕ))

lemma has_parent (b : N.Binary) (hv : v ∈ N.nodes) (hr : v ≠ N.root) :
    (N.parents v).Nonempty := by
  apply card_pos.mp
  change 0 < N.inDegree v
  rcases b.2.2.2 v hv hr with h|h
  · exact h.1.symm ▸ (show 0 < (1 : ℕ) from by decide)
  · exact h.1.symm ▸ (show 0 < (2 : ℕ) from by decide)

lemma children_bound (b : N.Binary) (hv : v ∈ N.nodes) : (N.children v).card ≤ 2 := by
  change N.outDegree v ≤ 2
  by_cases e : v = N.root
  · subst v
    rcases b.2.1 with he | he
    · exact he.le
    have hn : N.children N.root = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have a := child_iff.mp hu
      exact target_ne b a (mem_singleton.mp (he ▸ target_in a))
    simp [Network.outDegree,hn]
  rcases b.2.2.2 v hv e with h|h
  · rcases h.2 with h|h <;> simp [h]
  simp [h.2]

lemma one_retic_child (t : N.TreeChild) (hh : h ∈ N.reticulations)
    (hk : k ∈ N.reticulations) (e : (u,h) ∈ N.arcs) (f : (u,k) ∈ N.arcs) : h = k := by
  have hn : N.outDegree u ≠ 0 := fun eq =>
    source_internal e (mem_filter.mpr ⟨source_in e,eq⟩)
  obtain ⟨w,hw,hd⟩ := t.2 u (source_in e) hn
  have ne (j : ℕ) (hj : j ∈ N.reticulations) : w ≠ j := by
    rintro rfl
    exact (show 1 ≠ (2 : ℕ) from by decide) (hd.symm.trans (mem_filter.mp hj).2)
  by_contra neq
  have sub : ({w,h,k} : Finset ℕ) ⊆ N.children u := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hw,child_iff.mpr e,child_iff.mpr f⟩
  have bad := (card_le_card sub).trans (children_bound t.1 (source_in e))
  simp [ne h hh,ne k hk,neq] at bad

noncomputable abbrev first (N : Network) (h : ℕ) := (N.parents h).toList.headD 0
noncomputable abbrev last (N : Network) (h : ℕ) := (N.parents h).toList.getLast?.getD 0

lemma parent_pair (hh : h ∈ N.reticulations) :
    N.parents h = {first N h,last N h} ∧ first N h ≠ last N h := by
  have hc : (N.parents h).card = 2 := (mem_filter.mp hh).2
  obtain ⟨a,b,eq⟩ := List.length_eq_two.mp ((length_toList _).trans hc)
  have hs := (toList_toFinset (N.parents h)).symm
  rw [eq] at hs
  have hab : a ≠ b := by
    rintro rfl
    simp [hs] at hc
  simpa [first,last,eq] using And.intro hs hab

lemma forward (b : N.Binary) (P : ℕ → Prop)
    (step : ∀ v ∈ N.nodes, (∀ u, (u,v) ∈ N.arcs → P u) → P v) :
    ∀ v ∈ N.nodes, P v := by
  let R := fun x y : ↥N.nodes => TransGen (arcRel N.arcs) x.val y.val
  let : IsTrans _ R := ⟨fun _ _ _ h k => TransGen.trans h k⟩
  let : Std.Irrefl R := ⟨fun v => b.2.2.1 _⟩
  intro v hv
  refine (Finite.wellFounded_of_trans_of_irrefl R).induction (C:=fun i => P i.val) ⟨v,hv⟩ ?_
  intro i ih
  exact step _ i.property fun u e => ih ⟨_,source_in e⟩ (.single e)

lemma tree_leaf (b : N.TreeChild) (hv : v ∈ N.nodes) :
    ∃ w ∈ N.leaves, ReflTransGen (treeArc N) v w := by
  let R := fun x y : ↥N.nodes => TransGen (arcRel N.arcs) y.val x.val
  let : IsTrans _ R := ⟨fun _ _ _ h k => TransGen.trans k h⟩
  let : Std.Irrefl R := ⟨fun v => b.1.2.2.1 _⟩
  refine (Finite.wellFounded_of_trans_of_irrefl R).induction
    (C:=fun i => ∃ w ∈ N.leaves, ReflTransGen (treeArc N) i.val w) ⟨v,hv⟩ ?_
  intro i ih
  by_cases zero : N.outDegree i.val = 0
  · exact ⟨_,mem_filter.mpr ⟨i.property,zero⟩,.refl⟩
  obtain ⟨u,hu,deg⟩ := b.2 _ i.property zero
  have e := child_iff.mp hu
  obtain ⟨w,hw,p⟩ := ih ⟨u,target_in e⟩ (.single e)
  have no : u ∉ N.reticulations := fun h =>
    (show 1 ≠ (2 : ℕ) from by decide) (deg.symm.trans (mem_filter.mp h).2)
  exact ⟨_,hw,.head ⟨e,no⟩ p⟩

end SignedParsimony
