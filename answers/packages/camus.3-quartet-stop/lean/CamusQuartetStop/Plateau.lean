module
public import CamusQuartetStop.Paths
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset Filter
open scoped Classical


theorem pathLimit (F : Finset Addition) (hs : F ⊆ plateauEdges) (hc : plateauCompatible F) :
    F.card ≤ 3 := by
  let V := univ.filter fun i : Fin 16 => 8 ≤ i.val ∧ i.val ≤ 14
  have hV : V.card = 7 := by unfold V; decide
  have sub : F.biUnion cyclePath ⊆ V := by
    intro i hi
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hi
    obtain ⟨_,_,_,up,_,lo⟩ := productiveFacts e (hs he)
    exact mem_filter.mpr ⟨mem_univ _,lo i h,up i h⟩
  have dis : (F : Set Addition).PairwiseDisjoint cyclePath := fun {e} he {f} hf => hc e he f hf
  have bd := card_le_card sub
  rw [card_biUnion dis,hV] at bd
  have h := (sum_le_sum (s := F) (f := fun _ => 2) (g := fun e => (cyclePath e).card)
    fun e he => (productiveFacts e (hs he)).2.2.2.2.1).trans bd
  simp only [sum_const,smul_eq_mul] at h
  omega

private lemma boundF (F : Finset Addition) (hs : F ⊆ plateauEdges) (hc : plateauCompatible F) :
    (gainUnion plateauGain F ∩ targets).card ≤ min 3 (min (2 * F.card) (max 2 F.card)) := by
  refine le_trans (card_le_card inter_subset_left) ?_
  by_cases g : ∃ e ∈ F, 1 < (plateauGain e).card
  · obtain ⟨e,he,ge⟩ := g
    obtain ⟨bd,_,every,_⟩ := productiveFacts e (hs he)
    have only : F = {e} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr he)
      intro f hf
      apply mem_singleton.mpr
      by_contra ne
      obtain ⟨_,⟨i,hi,lo,hi'⟩,_⟩ := productiveFacts f (hs hf)
      exact disjoint_left.mp (hc f hf e he ne) hi (every ge i lo hi')
    rw [only]
    simpa [gainUnion] using bd
  · push Not at g
    have lim := pathLimit F hs hc
    have each := sum_le_sum (s := F) (f := fun e => (plateauGain e).card) (g := fun _ => 1) g
    simp only [sum_const,smul_eq_mul,mul_one] at each
    exact card_biUnion_le.trans (each.trans (by omega))

private lemma scoreBound (k : ℕ) :
    scoreAt plateauEdges plateauCompatible plateauGain targets k ≤ min 3 (min (2*k) (max 2 k)) := by
  apply Finset.sup_le
  intro F h
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
  obtain ⟨hs,he⟩ := mem_powersetCard.mp h
  have hk := mem_range.mp hj
  split
  · rename_i hc
    exact (boundF F hs hc).trans (by omega)
  · exact Nat.zero_le _

private lemma realizes (F : Finset Addition) (hs : F ⊆ plateauEdges) (hc : plateauCompatible F)
    (k : ℕ) (hk : F.card ≤ k) :
    (gainUnion plateauGain F ∩ targets).card ≤
      scoreAt plateauEdges plateauCompatible plateauGain targets k := by
  unfold scoreAt
  have h : F ∈ (range (k+1)).biUnion (fun j => plateauEdges.powersetCard j) :=
    mem_biUnion.mpr ⟨F.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨hs,rfl⟩⟩
  exact le_sup_of_le h (by simp [hc])

private lemma reachesTwo (k : ℕ) (hk : 1 ≤ k) :
    2 ≤ scoreAt plateauEdges plateauCompatible plateauGain targets k := by
  obtain ⟨he,hg⟩ := productiveDouble
  have h := realizes {(0,7)} (singleton_subset_iff.mpr he)
    (by simp [plateauCompatible]) k (by simpa using hk)
  simpa [gainUnion,hg] using h

theorem plateauLimit (k : ℕ) (hk : 3 ≤ k) :
    scoreAt plateauEdges plateauCompatible plateauGain targets k = 3 := by
  obtain ⟨he,hc,hg⟩ := productiveTriple
  apply le_antisymm ((scoreBound k).trans (min_le_left _ _))
  rw [← hg]
  exact realizes _ he hc k (le_trans (by decide) hk)

theorem caterpillar_plateau :
    scoreAt plateauEdges plateauCompatible plateauGain targets 0 = 0 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 1 = 2 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 2 = 2 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 3 = 3 := by
  exact ⟨Nat.eq_zero_of_le_zero (scoreBound 0),le_antisymm (scoreBound 1) (reachesTwo 1 le_rfl),
    le_antisymm (scoreBound 2) (reachesTwo 2 (by decide)),plateauLimit 3 le_rfl⟩

end CamusQuartetStop
