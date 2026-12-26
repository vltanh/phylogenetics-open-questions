module

public import LevelOneTriples.WitnessDefs

@[expose] public noncomputable section

namespace LevelOneTriples.Witness
open Finset Taxon

/-- Positions of the leaves on the two caterpillars, from shallow to deep. -/
structure OrderData where
  last : Bool → ℕ
  name : Bool → ℕ → Taxon
  pos : ∀ b, 0 < last b

structure Arranged (D : OrderData) (O : Finset Taxon) (c : Taxon → Bool) : Prop where
  colour : ∀ b i, i ≤ D.last b → c (D.name b i) = b
  unique : ∀ b i j, i ≤ D.last b → j ≤ D.last b → D.name b i = D.name b j → i = j
  sorted : ∀ b i j, i < j → j ≤ D.last b → priority (D.name b i) ≤ priority (D.name b j)
  exactSet : ∀ x, x ∈ ({Taxon.a, Taxon.b} ∪ O) ↔ ∃ b i, i ≤ D.last b ∧ D.name b i = x
  apart : ∀ b i, i ≤ D.last b → D.name b i ≠ .sentinel ∧ D.name b i ≠ .bottom ∧
    ∀ j, D.name b i ≠ .dummy j

theorem arrange (O : Finset Taxon) (c : Taxon → Bool) (h : Auxiliary O c) :
    ∃ D, Arranged D O c := by
  let V := ({Taxon.a, Taxon.b} : Finset Taxon) ∪ O
  let R (x y : Taxon) := decide (priority x ≤ priority y)
  let S (b : Bool) := V.filter fun x => c x = b
  let L (b : Bool) := (S b).toList.mergeSort R
  have perm (b : Bool) : (L b).Perm (S b).toList := List.mergeSort_perm _ _
  have mem (x : Taxon) (b : Bool) : x ∈ L b ↔ x ∈ V ∧ c x = b := by
    rw [(perm b).mem_iff, mem_toList, mem_filter]
  have len (b : Bool) : 2 ≤ (L b).length := by
    obtain ⟨x,hx,hc⟩ := h.2.2.2 b
    have xx : x ∈ S b := mem_filter.mpr ⟨mem_union_right _ hx,hc⟩
    rw [(perm b).length_eq, length_toList]
    apply one_lt_card.mpr
    cases b
    · exact ⟨x,xx,.a,mem_filter.mpr ⟨by simp [V],h.1⟩,(h.2.2.1 _ hx).1⟩
    · exact ⟨x,xx,.b,mem_filter.mpr ⟨by simp [V],h.2.1⟩,(h.2.2.1 _ hx).2.1⟩
  let D : OrderData := ⟨fun b => (L b).length-1,fun b i => (L b)[i]?.getD .a,
    fun b => by have := len b; omega⟩
  have inRange (b i) : i ≤ D.last b ↔ i < (L b).length := by
    change i ≤ (L b).length-1 ↔ _
    have := len b
    omega
  have get (b i) (hi : i < (L b).length) : D.name b i = (L b)[i] := by
    simp [D,List.getElem?_eq_getElem hi]
  have data (b i) (hi : i ≤ D.last b) : D.name b i ∈ V ∧ c (D.name b i) = b := by
    rw [← mem, get _ _ ((inRange b i).mp hi)]
    exact List.getElem_mem _
  refine ⟨D,fun b i hi => (data b i hi).2,?_,?_,?_,?_⟩
  · intro b i j hi hj he
    rw [get _ _ ((inRange b i).mp hi), get _ _ ((inRange b j).mp hj)] at he
    have nd : (L b).Nodup := (perm b).nodup_iff.mpr (nodup_toList _)
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp nd)
      (a₁ := ⟨i,(inRange b i).mp hi⟩) (a₂ := ⟨j,(inRange b j).mp hj⟩) he)
  · intro b i j hij hj
    have hj' := (inRange b j).mp hj
    have hi := hij.trans hj'
    rw [get _ _ hi, get _ _ hj']
    have pair : (L b).Pairwise (fun x y => R x y = true) := by
      apply List.pairwise_mergeSort
      · simp only [R, decide_eq_true_eq]
        exact fun _ _ _ => le_trans
      · simp only [R, Bool.or_eq_true, decide_eq_true_eq]
        exact fun _ _ => le_total _ _
    exact of_decide_eq_true (List.pairwise_iff_getElem.mp pair i j hi hj' hij)
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hi,e⟩ := List.getElem_of_mem ((mem x (c x)).mpr ⟨hx,rfl⟩)
      exact ⟨c x,i,(inRange _ _).mpr hi,(get _ _ hi).trans e⟩
    rintro ⟨b,i,hi,rfl⟩
    exact (data b i hi).1
  · intro b i hi
    have hv := (data b i hi).1
    simp only [V,mem_union,mem_insert,mem_singleton] at hv
    rcases hv with (he|he)|hx
    · simp [he]
    · simp [he]
    exact (h.2.2.1 _ hx).2.2

end LevelOneTriples.Witness
