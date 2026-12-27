module
public import CamusQuartetStop.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset Filter
open scoped Classical

private lemma rows : ∀ a b : Fin 16, legal (a,b) → (plateauGain (a,b)).Nonempty →
    (plateauGain (a,b)).card ≤ 2 ∧ (∃ i ∈ cyclePath (a,b), 9 ≤ i.val ∧ i.val ≤ 13) ∧
    (1 < (plateauGain (a,b)).card → ∀ i : Fin 16, 9 ≤ i.val → i.val ≤ 13 → i ∈ cyclePath (a,b)) ∧
    (∀ i ∈ cyclePath (a,b), i.val ≤ 14) ∧
    2 ≤ (cyclePath (a,b)).card ∧ (∀ i ∈ cyclePath (a,b), 8 ≤ i.val) := by
  decide +kernel

theorem productiveFacts (e : Addition) (he : e ∈ plateauEdges) :
    (plateauGain e).card ≤ 2 ∧ (∃ i ∈ cyclePath e, 9 ≤ i.val ∧ i.val ≤ 13) ∧
    (1 < (plateauGain e).card → ∀ i : Fin 16, 9 ≤ i.val → i.val ≤ 13 → i ∈ cyclePath e) ∧
    (∀ i ∈ cyclePath e, i.val ≤ 14) ∧
    2 ≤ (cyclePath e).card ∧ (∀ i ∈ cyclePath e, 8 ≤ i.val) := by
  obtain ⟨_,hlegal,hgain⟩ := mem_filter.mp he
  exact rows e.1 e.2 hlegal hgain

theorem productiveTriple :
    ({(1,2),(4,9),(6,5)} : Finset Addition) ⊆ plateauEdges ∧
    plateauCompatible {(1,2),(4,9),(6,5)} ∧
    (gainUnion plateauGain {(1,2),(4,9),(6,5)} ∩ targets).card = 3 := by
  refine ⟨?_,?_,?_⟩
  · simp only [insert_subset_iff,singleton_subset_iff,plateauEdges,mem_filter,mem_univ,true_and]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem productiveDouble :
    ((0,7) : Addition) ∈ plateauEdges ∧ (plateauGain (0,7) ∩ targets).card = 2 := by
  rw [plateauEdges,mem_filter]
  decide +kernel

end CamusQuartetStop
