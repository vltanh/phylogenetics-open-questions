module

public import SignedParsimony.SplitDefs
public import SignedParsimony.Pairs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

def violates (E : Energy) (p : Assignment) (e : Arc) : Prop :=
  ¬ (p e.1 ≠ p e.2 ↔ E.weight e < 0)

noncomputable def violations (E : Energy) (p : Assignment) := E.edges.filter (violates E p)

lemma penalty_count (E : Energy) (p : Assignment) :
    (violations E p).card = ∑ e ∈ E.edges, if violates E p e then 1 else 0 := by
  rw [← sum_filter,violations]
  simp

lemma deleted_edges (E : Energy) (D : Finset Arc) (e : Arc) :
    e ∈ (removeEdges E D).edges ↔ e ∈ E.edges ∧ e ∉ D := by
  by_cases h : e ∈ D <;> simp [removeEdges,h]

lemma mend (E : Energy) (p : Assignment) : Balanced (removeEdges E (violations E p)) := by
  refine ⟨p,?_⟩
  intro e he
  obtain ⟨h,hn⟩ := (deleted_edges _ _ _).mp he
  have ok : ¬ violates E p e := fun k => hn (mem_filter.mpr ⟨h,k⟩)
  simpa [removeEdges,hn] using not_not.mp ok

lemma few (E : Energy) (p : Assignment) (middle : Arc → Bool) :
    (violations E p).card ≤ bipartiteCost E p middle := by
  rw [penalty_count]
  refine sum_le_sum ?_
  intro e _
  unfold violates
  by_cases h : E.weight e < 0 <;>
    cases p e.1 <;> cases p e.2 <;> cases middle e <;> simp [h]

lemma choose_middle (E : Energy) (p : Assignment) :
    bipartiteCost E p (fun e => !(p e.1)) = (violations E p).card := by
  rw [penalty_count]
  refine sum_congr rfl ?_
  intro e _
  dsimp only
  unfold violates
  by_cases h : E.weight e < 0 <;> simp [h]
  by_cases he : p e.1 = p e.2
  · simp [he]
  have hn : p e.2 = !(p e.1) := by
    generalize p e.1 = a, p e.2 = b at he ⊢
    cases a <;> cases b <;> simp_all
  simp [hn]

/-- `thm:fpt` -/
theorem deletion_subdivision (E : Energy) (k : ℕ) :
    (∃ D, D ⊆ E.edges ∧ D.card ≤ k ∧ Balanced (removeEdges E D)) ↔
    ∃ p middle, bipartiteCost E p middle ≤ k := by
  constructor
  · rintro ⟨D,_,hk,p,hp⟩
    refine ⟨p,fun e => !(p e.1),?_⟩
    rw [choose_middle]
    apply le_trans _ hk
    apply card_le_card
    intro e he
    obtain ⟨h,bad⟩ := mem_filter.mp he
    by_contra hn
    apply bad
    simpa [removeEdges,hn] using hp e ((deleted_edges _ _ _).mpr ⟨h,hn⟩)
  rintro ⟨p,m,h⟩
  exact ⟨violations E p,filter_subset _ _,(few E p m).trans h,mend E p⟩

end SignedParsimony
