module

public import GhostTransfer.Plan

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V]
variable (I : Input V S)

theorem top_incoming {u v : V} (e : VEdge I u v) : ¬ Top I v := by
  simp [Top,e.1,e.2.2]

theorem component_root (v : V) : ∃ w, Top I w ∧ VReach I w v := by
  by_cases h : Top I v
  · exact ⟨v,h,.refl⟩
  · have hn : v ≠ I.root := fun e => h (Or.inl e)
    obtain ⟨u, hu, hp⟩ := component_root (I.parent v)
    have hv : I.crossed v = false := by
      cases he : I.crossed v
      · rfl
      · exact (h (Or.inr he)).elim
    exact ⟨u,hu,hp.tail ⟨hn,rfl,hv⟩⟩
termination_by I.depth v
decreasing_by exact I.parent_depth _ hn

theorem comparable_above {u v w : V} (hu : VReach I u w) (hv : VReach I v w) :
    VReach I u v ∨ VReach I v u := by
  induction hu with
  | refl => exact Or.inr hv
  | @tail x y hx ex ih =>
    cases hv with
    | refl => exact Or.inl (hx.tail ex)
    | @tail z _ hz ez =>
      have h : z = x := ez.2.1.symm.trans ex.2.1
      subst z
      exact ih hz

theorem top_unique {u v w : V} (tu : Top I u) (tv : Top I v)
    (hu : VReach I u w) (hv : VReach I v w) : u = v := by
  have aux : ∀ {a b}, VReach I a b → Top I b → a = b := by
    intro a b h t
    cases h with
    | refl => rfl
    | tail _ e => exact (top_incoming I e t).elim
  rcases comparable_above I hu hv with h | h
  · exact aux h tv
  · exact (aux h tu).symm

theorem child_unique {u v w z : V} (ev : VEdge I u v) (ew : VEdge I u w)
    (hv : VReach I v z) (hw : VReach I w z) : v = w := by
  have aux : ∀ {a b}, VEdge I u a → VEdge I u b → VReach I a b → a = b := by
    intro a b ha hb h
    cases h with
    | refl => rfl
    | @tail x y hx e =>
      have xx : x = u := e.2.1.symm.trans hb.2.1
      subst x
      exact (not_lt_of_ge (vreache_depth I hx) (edge_depth I ha)).elim
  rcases comparable_above I hv hw with h | h
  · exact aux ev ew h
  · exact (aux ew ev h).symm

namespace Core

variable {I} (A : Core I)

theorem stop (u : V) : ∃ v, VReach I u v ∧ A.back u = A.back v ∧
    A.front u = A.front v ∧ (I.event v = .leaf ∨ Retain I A.front v) := by
  by_cases hu : I.event u = .leaf ∨ Retain I A.front u
  · exact ⟨u,.refl,rfl,rfl,hu⟩
  obtain ⟨v,hv⟩ := vertical_some I u (fun h => hu (Or.inl h))
  have h : ¬ Retain I A.front u := fun e => hu (Or.inr e)
  obtain ⟨w,hw,hb,hf,hx⟩ := stop v
  have he := A.previous u v hv
  rw [ite_eq_right h] at he
  exact ⟨w, .head hv hw, he.symm.trans hb, (A.pass u v h hv).trans hf, hx⟩
termination_by I.height u
decreasing_by exact edge_height I hv

theorem front_inner {u w : V} (e : A.front u = .inl w) :
    VReach I u w ∧ A.back u = A.back w ∧ Retain I A.front w := by
  obtain ⟨v,hv,hb,hf,h|h⟩ := A.stop u
  · rw [e,A.leaf v h] at hf
    contradiction
  · rw [e,A.split v h] at hf
    cases hf
    exact ⟨hv,hb,h⟩

theorem front_species {u : V} {s : S} (e : A.front u = .inr s) :
    ∃ l : Leaf I, VReach I u l.val ∧ A.back u = A.back l.val ∧ I.species l.val = s := by
  obtain ⟨v,hv,hb,hf,h|h⟩ := A.stop u
  · rw [e,A.leaf v h] at hf
    exact ⟨⟨v,h⟩,hv,hb,(Sum.inr.inj hf).symm⟩
  · rw [e,A.split v h] at hf
    contradiction

/-- `lem:front` Each front represents the vertical support of its vertex. -/
theorem support (u : V) (s : S) : Support I u s ↔ signal I (A.front u) s := by
  by_cases l : I.event u = .leaf
  · rw [A.leaf u l,signal]
    constructor
    · rintro ⟨v,_,h,hv⟩
      rcases Relation.ReflTransGen.cases_head h with he|⟨w,hw,_⟩
      · exact (congrArg I.species he).trans hv
      · exact (edge_parent I hw l).elim
    · exact fun e => ⟨u,l,.refl,e⟩
  by_cases r : Retain I A.front u
  · rw [A.split u r,signal]
  have aux : ∀ v, VEdge I u v → (Support I v s ↔ signal I (A.front u) s) := by
    intro v hv
    rw [A.pass u v r hv]
    exact support v s
  constructor
  · rintro ⟨v,hv,h,hx⟩
    rcases Relation.ReflTransGen.cases_head h with he|⟨w,hw,hp⟩
    · exact (l (he.symm ▸ hv)).elim
    · exact (aux w hw).mp ⟨v,hv,hp,hx⟩
  · obtain ⟨v,hv⟩ := vertical_some I u l
    exact fun h => support_mono I (.single hv) ((aux v hv).mpr h)
termination_by I.height u
decreasing_by exact edge_height I hv

/-- `lem:retained` A speciation with diverse support retains its own branch vertex. -/
theorem diverse_kept (d : Diverse I) {u : V} (hu : I.event u = .speciation) :
    Retain I A.front u := by
  by_contra r
  obtain ⟨s,t,hs,ht,hne⟩ := d u hu
  rw [A.support u s] at hs
  rw [A.support u t] at ht
  cases e : A.front u with
  | inr x =>
    rw [e,signal] at hs ht
    exact hne (hs.symm.trans ht)
  | inl z =>
    have h := I.branching u (by simp [hu])
    obtain ⟨v,hv,w,hw,vw⟩ := Finset.one_lt_card.mp h
    obtain ⟨hn,hp⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨hm,hq⟩ := (Finset.mem_filter.mp hw).2
    have ev : VEdge I u v := ⟨hn,hp,spec_children_vertical I hu hp⟩
    have ew : VEdge I u w := ⟨hm,hq,spec_children_vertical I hu hq⟩
    exact vw (child_unique I ev ew
      (A.front_inner ((A.pass u v r ev).symm.trans e)).1
      (A.front_inner ((A.pass u w r ew).symm.trans e)).1)

variable [Fintype S] [DecidableEq S]

theorem top_split (h : active I) (hs : 2 ≤ Fintype.card S) :
    ∃ v w, Top I v ∧ Top I w ∧ A.front v ≠ A.front w := by
  obtain ⟨t,ht⟩ := h
  have tr : Top I I.root := .inl rfl
  have tt : Top I t := .inr ht
  by_contra neg
  have key : ∀ x, Top I x → A.front I.root = A.front x := by
    intro x tx
    by_contra ne
    exact neg ⟨_,_,tr,tx,ne⟩
  cases e : A.front I.root with
  | inl z =>
    exact transferred_ne_root I ht (top_unique I tt tr
      (A.front_inner ((key t tt).symm.trans e)).1 (A.front_inner e).1)
  | inr s =>
    have bound : (univ : Finset S) ⊆ {s} := by
      intro y _
      obtain ⟨l,hl,hy⟩ := I.species_surjective y
      obtain ⟨u,hu,hp⟩ := component_root I l
      have hh := (A.support u y).mp ⟨l,hl,hp,hy⟩
      rw [← key u hu,e,signal] at hh
      exact mem_singleton.mpr hh.symm
    have le := Finset.card_le_card bound
    simp at le
    omega

theorem single_top (h : ¬ active I) (hs : 2 ≤ Fintype.card S) :
    ∃ z, A.front I.root = .inl z := by
  cases e : A.front I.root with
  | inl z => exact ⟨z,rfl⟩
  | inr s =>
    have bound : (univ : Finset S) ⊆ {s} := by
      intro y _
      obtain ⟨l,hl,hy⟩ := I.species_surjective y
      obtain ⟨u,hu,hp⟩ := component_root I l
      have he : u = I.root := hu.resolve_right (fun t => h ⟨u,t⟩)
      subst u
      have hh := (A.support I.root y).mp ⟨l,hl,hp,hy⟩
      rw [e,signal] at hh
      exact mem_singleton.mpr hh.symm
    have le := Finset.card_le_card bound
    simp at le
    omega

end Core

end
end GhostTransfer
