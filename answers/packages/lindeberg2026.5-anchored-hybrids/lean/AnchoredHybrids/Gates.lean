module

public import AnchoredHybrids.Realize
public import AnchoredHybrids.Lower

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

lemma tip_parent (x : LeafLabel I X) :
    ∃ u : Site T, u < tip x ∧ ∀ v, v < tip x → v ≤ u := by
  have nt (v : Site T) (h : v < tip x) (y : LeafLabel I X) (he : v = tip y) : False := by
    subst v
    exact h.ne (tip_last h.le).symm
  by_cases hp : ∃ i, Augmented T.data x = Principal i
  · obtain ⟨i,hi⟩ := hp
    refine ⟨row i,lt_of_le_of_ne (row_tip.mpr ?_) (by simp),?_⟩
    · rw [hi]
      exact in_principal.mpr le_rfl
    intro v hv
    cases v with
    | root => exact root_le _
    | row j =>
      change i ≤ j
      exact in_principal.mp (hi ▸ row_tip.mp hv.le)
    | gate s =>
      have hs : s.val = Augmented T.data x := hv.le
      exact ((mem_filter.mp s.property).2.2 i (hs.trans hi)).elim
    | tip y => exact (nt _ hv _ rfl).elim
  push Not at hp
  by_cases hn : (Augmented T.data x).Nonempty
  · have hs : Augmented T.data x ∈ MixedSignatures T.data := by
      refine mem_filter.mpr ⟨?_,hn,hp⟩
      cases x with
      | inl y => exact mem_image.mpr ⟨y,mem_univ _,rfl⟩
      | inr z => exact (hp z.1 rfl).elim
    let s : ↥(MixedSignatures T.data) := ⟨_,hs⟩
    refine ⟨gate s,lt_of_le_of_ne (show s.val = Augmented T.data x from rfl) (by simp),?_⟩
    intro v hv
    cases v with
    | root => exact root_le _
    | row j => exact row_tip.mp hv.le
    | gate t => exact Subtype.ext (show t.val = s.val from hv.le)
    | tip y => exact (nt _ hv _ rfl).elim
  refine ⟨root,lt_of_le_of_ne (root_le _) (by simp),?_⟩
  intro v hv
  cases v with
  | root => exact le_rfl
  | row j => exact (hn ⟨j,row_tip.mp hv.le⟩).elim
  | gate s =>
    have hs : s.val = Augmented T.data x := hv.le
    exact (hn (hs ▸ (mem_filter.mp s.property).2.1)).elim
  | tip y => exact (nt _ hv _ rfl).elim

lemma hybrid_gate (hf : ForestOrder I) {u : Site T}
    (h : Hybrid (diagram e) (e u)) : ∃ s, u = gate s := by
  cases u with
  | root =>
    apply False.elim
    exact diagram_nonhybrid (fun b _ h _ => (h.lt.not_ge (root_le b)).elim) h
  | row i =>
    apply False.elim
    exact diagram_nonhybrid (fun _ _ h k => anchor_chain hf i h.le k.le) h
  | gate s => exact ⟨s,rfl⟩
  | tip x =>
    apply False.elim
    obtain ⟨u,hu,hmax⟩ := tip_parent (T:=T) x
    refine diagram_nonhybrid ?_ h
    intro b c hb hc
    have hc' := hmax c hc.lt
    have he : c = u := by
      by_contra hn
      exact hc.2 (hc'.lt_of_ne hn) hu
    exact .inl (he.symm ▸ hmax b hb.lt)

lemma gate_surjection (hf : ForestOrder I) (e : Site T ≃ V) :
    HybridCount (diagram e) ≤ (MixedSignatures T.data).card := by
  let f := fun s : ↥(MixedSignatures T.data) => e (gate s)
  rw [← Fintype.card_coe,← card_univ]
  apply card_le_card_of_surjOn f
  intro v hv
  obtain ⟨u,rfl⟩ := e.surjective v
  obtain ⟨s,he⟩ := hybrid_gate hf (mem_filter.mp hv).2
  subst u
  exact ⟨s,mem_univ _,rfl⟩

lemma gate_count (hf : ForestOrder I) (hne : Nonempty (LeafLabel I X)) (e : Site T ≃ V) :
    HybridCount (diagram e) = (MixedSignatures T.data).card :=
  le_antisymm (gate_surjection hf e)
    (anchored_global_lower T.data _ _ _ (realizes (e:=e) hf hne))

end Site

/-- `thm:global` -/
theorem ancestor_forest_optimum
    (m : X → Finset I) (hf : ForestOrder I) (hu : ∀ x, Upward (m x))
    (hne : Nonempty (LeafLabel I X)) :
    ∃ (n : Nat) (g : DAG (Fin n)) (row : I ↪ Fin n) (leaf : LeafLabel I X ↪ Fin n),
      Rooted g ∧ RealizesAnchored m g row leaf ∧ HybridCount g = (MixedSignatures m).card := by
  let T : Table I X := ⟨m,hu⟩
  let e := Fintype.equivFin (Site T)
  exact ⟨_,diagram e,Site.rows e,Site.tips e,Site.rooted e,Site.realizes hf hne,
    Site.gate_count hf hne e⟩

end Proof

end AnchoredHybridsDraft
