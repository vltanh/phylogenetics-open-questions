module

public import EQSCherry.WeightedRecovery

@[expose] public section

set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2800000

namespace EQSCherry
open Finset
open scoped BigOperators

/-- The split family is the actual tree 01|23. Each finite side axiom is checked
by reduction; the all-size recovery theorem does not depend on these finite checks. -/
theorem fourTaxon_binary : BinarySystem (univ : Finset (Fin 4)) fourTaxonSides := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide

private theorem fourTaxon_vertices {V : Finset (Finset (Fin 4))}
    (h : Tripod (univ : Finset (Fin 4)) fourTaxonSides V) :
    V=fourTaxonVertexLeft ∨ V=fourTaxonVertexRight := by
  let valid (W : Finset (Finset (Fin 4))) :=
    (∀ A ∈ W, ∀ B ∈ W, A ≠ B → Disjoint A B) ∧ W.biUnion id = univ
  letI : DecidablePred valid := fun W => by unfold valid; infer_instance
  have check : (fourTaxonSides.powersetCard 3).filter valid ⊆
      {fourTaxonVertexLeft, fourTaxonVertexRight} := by
    decide
  have hV : V ∈ (fourTaxonSides.powersetCard 3).filter valid :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h.sides, h.three⟩, h.disjoint, h.cover⟩
  simpa only [mem_insert, mem_singleton] using check hV

local instance (V : Finset (Finset (Fin 4))) (a b c d : Fin 4) :
    Decidable (At V a b c d) := by
  unfold At
  infer_instance

/-- Equal true and false weights satisfy equality of the geometric margins. -/
theorem fourTaxon_equal_margin (t : ℝ) :
    WeightedMargin (univ : Finset (Fin 4)) fourTaxonSides (univ : Finset (Fin 2))
      (fun _ => t) fourTaxonRecords t t ↔ 0 ≤ t := by
  constructor
  · intro h
    exact h.nonnegative 0 (mem_univ _)
  · intro ht
    have valid : WeightedValid (univ : Finset (Fin 4)) (univ : Finset (Fin 2))
        fourTaxonRecords := by
      unfold WeightedValid Quartet.In Quartet.Distinct
      decide
    have good : ∀ V ∈ ({fourTaxonVertexLeft,fourTaxonVertexRight} : Finset _),
        ∀ W ∈ ({fourTaxonVertexLeft,fourTaxonVertexRight} : Finset _), V ≠ W →
        Connects V W (fourTaxonRecords 0) ∧ ¬Connects V W (fourTaxonRecords 1) := by
      intro V hv W hw ne
      simp only [mem_insert, mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact (ne rfl).elim
      · unfold Connects Witness
        decide
      · unfold Connects Witness
        decide
      · exact (ne rfl).elim
    have bad : ∀ V ∈ ({fourTaxonVertexLeft,fourTaxonVertexRight} : Finset _),
        ¬BadAt V (fourTaxonRecords 0) ∧ BadAt V (fourTaxonRecords 1) := by
      intro V hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> unfold BadAt <;> decide
    refine ⟨fun _ _ => ht,valid,?_,?_⟩
    · intro V hV W hW ne
      have v : V ∈ ({fourTaxonVertexLeft,fourTaxonVertexRight} : Finset _) := by
        rcases fourTaxon_vertices hV with rfl|rfl <;> simp
      have w : W ∈ ({fourTaxonVertexLeft,fourTaxonVertexRight} : Finset _) := by
        rcases fourTaxon_vertices hW with rfl|rfl <;> simp
      obtain ⟨yes,no⟩ := good V v W w ne
      simp [weightedMass,Fin.sum_univ_two,yes,no]
    · intro V hV
      have v : V ∈ ({fourTaxonVertexLeft,fourTaxonVertexRight} : Finset _) := by
        rcases fourTaxon_vertices hV with rfl|rfl <;> simp
      obtain ⟨no,yes⟩ := bad V v
      simp [weightedMass,Fin.sum_univ_two,no,yes]

/-- At equality, a minimum pair can be a false cherry. This proves that the strict
uniform gap in the theorem cannot be weakened to a non-strict gap. -/
theorem fourTaxon_false_minimum (t : ℝ) (ht : 0 ≤ t) :
    MinimumGood (univ : Finset (Fin 4)) (univ : Finset (Fin 2))
      (fun _ => t) fourTaxonRecords 0 2 ∧ ¬Cherry fourTaxonSides 0 2 ∧
      weightedGood (univ : Finset (Fin 2)) (fun _ => t) fourTaxonRecords 0 1 = t ∧
      weightedGood (univ : Finset (Fin 2)) (fun _ => t) fourTaxonRecords 0 2 = t := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a _ b _ ne
    fin_cases a <;> fin_cases b
    all_goals norm_num [weightedGood,weightedMass,Fin.sum_univ_two,
      fourTaxonRecords,Separated] at *
    all_goals linarith
  · unfold Cherry
    decide
  · norm_num [weightedGood,weightedMass,Fin.sum_univ_two,fourTaxonRecords,Separated]
  · norm_num [weightedGood,weightedMass,Fin.sum_univ_two,fourTaxonRecords,Separated]

/-- Equality of the margins allows a complete run returning the wrong tree. -/
theorem fourTaxon_wrong_run (t : ℝ) (ht : 0 ≤ t) :
    ∃ R, WeightedDecodes (fun _ : Fin 2 => t) (univ : Finset (Fin 4))
      (univ : Finset (Fin 2)) fourTaxonRecords R ∧ R ≠ fourTaxonSides := by
  refine ⟨expandSides (univ : Finset (Fin 4)) 0 2
    (trivialSides ((univ : Finset (Fin 4)).erase 2)),?_,?_⟩
  · exact .step (x:=0) (y:=2) (by decide) (by decide) (by decide) (by decide)
      (fourTaxon_false_minimum t ht).1 (.stop _ _ _ (by decide))
  · decide

end EQSCherry
