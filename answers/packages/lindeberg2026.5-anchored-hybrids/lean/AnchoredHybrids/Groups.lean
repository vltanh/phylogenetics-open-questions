module

public import AnchoredHybrids.Gates
public import AnchoredHybrids.Floor

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
  [PartialOrder I] [DecidableLE I] {T : Table I X}
variable {V : Type*} [Fintype V] [DecidableEq V] {e : Site T ≃ V}

namespace Site

open scoped Classical

def InGroup (e : Site T ≃ V) (i : I) (v : V) : Prop :=
  ∃ j, ReflTransGen (Overlap T.data) i j ∧ Descends (diagram e) (e (row j)) v

variable {i j : I} {u v : V}

lemma meet_group (ha : AllIncomparable I) (hne : Nonempty (LeafLabel I X))
    (h : InGroup e i v) (p : Descends (diagram e) (e (row j)) v) :
    ReflTransGen (Overlap T.data) i j := by
  obtain ⟨k,hk,q⟩ := h
  obtain ⟨w,rfl⟩ := e.surjective v
  obtain ⟨x,hx⟩ := covers_tips hne w
  have hj := row_tip.mp ((diagram_path.mp p).trans hx)
  have hl := row_tip.mp ((diagram_path.mp q).trans hx)
  cases x with
  | inl x => exact hk.tail ⟨x,hl,hj⟩
  | inr a =>
    have he := (ha a.1 k (in_principal.mp hl)).symm.trans (ha a.1 j (in_principal.mp hj))
    exact he ▸ hk

lemma entry_row (e : Site T ≃ V) (hu : u ≠ e root) (he : Edge (diagram e) u v) :
    ∃ i, Descends (diagram e) (e (row i)) u := by
  obtain ⟨a,rfl⟩ := e.surjective u
  obtain ⟨b,rfl⟩ := e.surjective v
  cases a with
  | root => exact (hu rfl).elim
  | row i => exact ⟨i,.refl⟩
  | gate s =>
    obtain ⟨i,hi⟩ := (mem_filter.mp s.property).2.1
    exact ⟨i,diagram_path.mpr (show (row i : Site T) ≤ gate s from hi)⟩
  | tip x =>
    have h := diagram_edge.mp he
    exact (h.lt.ne (tip_last h.le).symm).elim

lemma member_walk (ha : AllIncomparable I) (hne : Nonempty (LeafLabel I X))
    (h : InGroup e i u) (t : Walk (diagram e) (· ≠ e root) u v) : InGroup e i v := by
  induction t with
  | refl => exact h
  | @tail a b _ step ih =>
    rcases step.2.2 with f | f
    · obtain ⟨j,hj,p⟩ := ih
      exact ⟨j,hj,down p (.single f)⟩
    obtain ⟨j,p⟩ := entry_row e step.2.1 f
    exact ⟨j,meet_group ha hne ih (down p (.single f)),p⟩

omit [Fintype V] in
lemma avoid_in_block {g : DAG V} {s : Finset V} {z : V} (hb : Biconnected g s)
    (hu : u ∈ s) (hv : v ∈ s) (nu : u ≠ z) (nv : v ≠ z) :
    Walk g (· ≠ z) u v := by
  by_cases hz : z ∈ s
  · have h := hb.2.2 z hz u (mem_erase.mpr ⟨nu,hu⟩) v (mem_erase.mpr ⟨nv,hv⟩)
    exact Walk.relax (P:=fun w => w ∈ s.erase z) h (fun _ hw => (mem_erase.mp hw).1)
  exact Walk.relax (P:=fun w => w ∈ s) (hb.2.1 u hu v hv)
    (fun _ hw he => hz (he ▸ hw))

lemma gate_component (ha : AllIncomparable I) (hne : Nonempty (LeafLabel I X))
    {s : Finset V} (hb : Biconnected (diagram e) s)
    {p q : ↥(MixedSignatures T.data)} (hp : e (gate p) ∈ s) (hq : e (gate q) ∈ s)
    (hi : i ∈ p.val) (hj : j ∈ q.val) :
    ReflTransGen (Overlap T.data) i j := by
  have path := avoid_in_block (z:=e root) hb hp hq (by simp) (by simp)
  have base : InGroup e i (e (gate p)) := ⟨i,.refl,diagram_path.mpr hi⟩
  exact meet_group ha hne (member_walk ha hne base path) (diagram_path.mpr hj)

omit [Fintype I] [DecidableEq I] [DecidableLE I] in
lemma antichain_forest (ha : AllIncomparable I) : ForestOrder I := by
  intro i j k ij ik
  exact .inl ((ha i j ij).symm ▸ ik)

lemma gate_level (ha : AllIncomparable I) (hne : Nonempty (LeafLabel I X))
    (e : Site T ≃ V) : Level (diagram e) ≤ BlockBudget T.data := by
  apply Finset.sup_le
  intro s hs
  let hybrid := s.filter (Hybrid (diagram e))
  change hybrid.card ≤ _
  by_cases hn : hybrid.Nonempty
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨u,rfl⟩ := e.surjective v
    obtain ⟨hu,hg⟩ := mem_filter.mp hv
    obtain ⟨p,he⟩ := hybrid_gate (antichain_forest ha) hg
    subst u
    obtain ⟨i,hi⟩ := (mem_filter.mp p.property).2.1
    apply Finset.le_sup_of_le (mem_univ i)
    let Z := (MixedSignatures T.data).filter fun t =>
      ∀ j ∈ t, ReflTransGen (Overlap T.data) i j
    change _ ≤ Z.card
    let f : ↥Z → V := fun t => e (gate ⟨t.val,(mem_filter.mp t.property).1⟩)
    rw [← Fintype.card_coe Z,← card_univ]
    apply card_le_card_of_surjOn f
    intro w hw
    obtain ⟨z,rfl⟩ := e.surjective w
    obtain ⟨hz,hzg⟩ := mem_filter.mp hw
    obtain ⟨q,hq⟩ := hybrid_gate (antichain_forest ha) hzg
    subst z
    have hh : q.val ∈ Z := mem_filter.mpr ⟨q.property,fun _ hj =>
      gate_component ha hne (mem_filter.mp hs).2 hu hz hi hj⟩
    exact ⟨⟨q.val,hh⟩,mem_univ _,rfl⟩
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

end Site

/-- `thm:block` -/
theorem antichain_simultaneous_optimum
    (m : X → Finset I) (ha : AllIncomparable I) (hne : Nonempty (LeafLabel I X)) :
    ∃ (n : Nat) (g : DAG (Fin n)) (row : I ↪ Fin n) (leaf : LeafLabel I X ↪ Fin n),
      Rooted g ∧ RealizesAnchored m g row leaf ∧
        HybridCount g = (MixedSignatures m).card ∧ Level g = BlockBudget m := by
  have hu : ∀ x, Upward (m x) := fun _ i hi j hij => (ha i j hij) ▸ hi
  let T : Table I X := ⟨m,hu⟩
  let e := Fintype.equivFin (Site T)
  have hf := Site.antichain_forest ha
  have hg := Site.realizes (e:=e) hf hne
  exact ⟨_,diagram e,Site.rows e,Site.tips e,Site.rooted e,hg,Site.gate_count hf hne e,
    le_antisymm (Site.gate_level ha hne e) (antichain_block_lower m ha _ _ _ hg (Site.rooted e))⟩

end Proof

end AnchoredHybridsDraft
