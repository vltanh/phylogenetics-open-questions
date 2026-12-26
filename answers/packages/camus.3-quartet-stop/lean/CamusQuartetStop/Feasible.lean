module
public import CamusQuartetStop.FeasibleDefs
public import CamusQuartetStop.Cover
import Mathlib.Tactic

@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset
open scoped Classical

private lemma supports : ∀ a b : Fin 16, legal (a,b) → (supportedGain (a,b)).Nonempty →
    (supportedGain (a,b)).card ≤ 2 ∧ (∃ i ∈ cyclePath (a,b), 9 ≤ i.val ∧ i.val ≤ 13) ∧
    (1 < (supportedGain (a,b)).card → ∀ i : Fin 16, 9 ≤ i.val → i.val ≤ 13 → i ∈ cyclePath (a,b)) := by
  decide +kernel

theorem feasibleCover :
    ({(1,2),(4,9),(6,5)} : Finset Addition) ⊆ supportedEdges ∧
    plateauCompatible {(1,2),(4,9),(6,5)} ∧
    covers supportedGain {(1,2),(4,9),(6,5)} supported := by
  refine ⟨?_,?_,?_⟩
  · simp only [insert_subset_iff,singleton_subset_iff,supportedEdges,mem_filter,mem_univ,true_and]
    decide +kernel
  · decide +kernel
  · unfold covers
    decide +kernel

private lemma small (k : ℕ) (hk : k ≤ 2) :
    scoreAt supportedEdges plateauCompatible supportedGain supported k ≤ 2 := by
  apply Finset.sup_le
  intro F h
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
  obtain ⟨hs,he⟩ := mem_powersetCard.mp h
  have hj' := mem_range.mp hj
  have facts (e) (he : e ∈ F) := supports e.1 e.2
    (mem_filter.mp (hs he)).2.1 (mem_filter.mp (hs he)).2.2
  split
  · rename_i hc
    refine le_trans (card_le_card inter_subset_left) ?_
    by_cases g : ∃ e ∈ F, 1 < (supportedGain e).card
    · obtain ⟨e,he,ge⟩ := g
      obtain ⟨bd,_,every⟩ := facts e he
      have only : F = {e} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr he)
        intro f hf
        apply mem_singleton.mpr
        by_contra ne
        obtain ⟨i,hi,lo,hi'⟩ := (facts f hf).2.1
        exact disjoint_left.mp (hc f hf e he ne) hi (every ge i lo hi')
      rw [only]
      simpa [gainUnion] using bd
    · push Not at g
      have each := sum_le_sum (s := F) (f := fun e => (supportedGain e).card) (g := fun _ => 1) g
      simp only [sum_const,smul_eq_mul,mul_one] at each
      exact card_biUnion_le.trans (each.trans (by omega))
  · exact Nat.zero_le _

private lemma twice (k : ℕ) (hk : 1 ≤ k) :
    2 ≤ scoreAt supportedEdges plateauCompatible supportedGain supported k := by
  have h : ({(0,7)} : Finset Addition) ∈
      (range (k+1)).biUnion (fun j => supportedEdges.powersetCard j) := by
    refine mem_biUnion.mpr ⟨1,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨?_,by simp⟩⟩
    rw [singleton_subset_iff, supportedEdges, mem_filter]
    decide +kernel
  have eq : 2 = (gainUnion supportedGain {(0,7)} ∩ supported).card := by decide +kernel
  exact le_sup_of_le h (by simp [plateauCompatible,eq])

theorem feasiblePlateau :
    scoreAt supportedEdges plateauCompatible supportedGain supported 0 = 0 ∧
    scoreAt supportedEdges plateauCompatible supportedGain supported 1 = 2 ∧
    scoreAt supportedEdges plateauCompatible supportedGain supported 2 = 2 ∧
    (∀ k : ℕ, 3 ≤ k → scoreAt supportedEdges plateauCompatible supportedGain supported k = 3) ∧
    coverBudget supportedEdges plateauCompatible supportedGain supported = (3 : WithTop ℕ) := by
  obtain ⟨he,hc,hg⟩ := feasibleCover
  have facts := lower_bound_and_saturation supportedEdges plateauCompatible supportedGain
    supported supported (by simp [plateauCompatible]) (Subset.refl _) _ he hc hg
  have card : supported.card = 3 := by decide +kernel
  have top : coverBudget supportedEdges plateauCompatible supportedGain supported ≤ (3 : WithTop ℕ) := by
    simpa using facts.2.1
  have low : ¬ coverBudget supportedEdges plateauCompatible supportedGain supported ≤ (↑(2:ℕ) : WithTop ℕ) := by
    rw [facts.2.2,card]
    exact ne_of_lt (lt_of_le_of_lt (small 2 le_rfl) (by decide))
  refine ⟨?_,le_antisymm (small 1 (by decide)) (twice 1 le_rfl),
    le_antisymm (small 2 le_rfl) (twice 2 (by decide)), ?_, ?_⟩
  · simp [scoreAt,gainUnion]
  · intro k hk
    exact ((facts.2.2 k).mp (top.trans (WithTop.coe_le_coe.mpr hk))).trans card
  · generalize coverBudget supportedEdges plateauCompatible supportedGain supported = u at *
    cases u with
    | top => exact False.elim (not_le.mpr (WithTop.coe_lt_top (3 : ℕ)) top)
    | coe k =>
      have h₁ : k ≤ 3 := WithTop.coe_le_coe.mp top
      have h₂ : ¬ k ≤ 2 := fun h => low (WithTop.coe_le_coe.mpr h)
      rw [show k = 3 by omega]
      rfl

end CamusQuartetStop
