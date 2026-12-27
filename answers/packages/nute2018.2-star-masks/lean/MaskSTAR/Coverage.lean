module
public import MaskSTAR.Correction
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MaskSTAR
open Finset
open scoped Classical

variable {α : Type} [DecidableEq α]

theorem strictGrowth (U B M : Finset α) (i : α) (P : Finset α → ℝ)
    (nn : ∀ R ⊆ U, 0 ≤ P R) (sub : M ⊆ U) (pos : 0 < P M)
    (bi : i ∈ B) (mi : i ∉ M) (hit : (B ∩ M).Nonempty) :
    response U P raw {i} < response U P raw B := by
  apply sum_lt_sum
  · intro R hr
    apply mul_le_mul_of_nonneg_left _ (nn R (mem_powerset.mp hr))
    by_cases h : i ∈ R
    · have b : (B ∩ R).Nonempty := ⟨i, mem_inter.mpr ⟨bi, h⟩⟩
      simp [raw, target, b.ne_empty, h]
    have e : ({i} : Finset α) ∩ R = ∅ := by ext; simp; aesop
    rw [e]
    unfold raw target
    simp
    split <;> norm_num
  · refine ⟨M, mem_powerset.mpr sub, ?_⟩
    have e : ({i} : Finset α) ∩ M = ∅ := by ext; simp; aesop
    simp [raw, target, e, hit.ne_empty, pos]

theorem onlyExtremes (U B : Finset α) (P : Finset α → ℝ)
    (h : ∀ M ⊆ U, M ≠ ∅ → M ≠ U → P M = 0) (sub : B ⊆ U) :
    response U P raw B = target (P U) B := by
  unfold response
  rw [sum_eq_single U]
  · by_cases e : B = ∅ <;> simp [raw, target, sub, e]
  · intro M hm ne
    by_cases e : M = ∅
    · simp [raw, target, e]
    rw [h M (mem_powerset.mp hm) e ne, zero_mul]
  simp

theorem missingWitness (U M : Finset α) (three : 3 ≤ U.card)
    (non : M.Nonempty) (proper : M ⊂ U) :
    ∃ B ⊆ U, B.card = U.card-1 ∧ ∃ i ∈ B, i ∉ M ∧ (B ∩ M).Nonempty := by
  obtain ⟨i, iu, im⟩ := not_subset.mp proper.2
  obtain ⟨j,jm⟩ := non
  have h : ¬ U ⊆ ({i,j} : Finset α) := by
    intro sub
    have upper := card_le_card sub
    have : ({i,j} : Finset α).card ≤ 2 := by
      simpa using card_insert_le i ({j} : Finset α)
    omega
  obtain ⟨k, ku, kn⟩ := not_subset.mp h
  simp only [mem_insert, mem_singleton, not_or] at kn
  refine ⟨U.erase k, erase_subset _ _, card_erase_of_mem ku, i,
    mem_erase.mpr ⟨Ne.symm kn.1, iu⟩, im, j, mem_inter.mpr ⟨?_,jm⟩⟩
  exact mem_erase.mpr ⟨Ne.symm kn.2, proper.1 jm⟩

theorem nonflat (U M : Finset α) (P : Finset α → ℝ)
    (three : 3 ≤ U.card) (non : M.Nonempty) (proper : M ⊂ U)
    (nn : ∀ R ⊆ U, 0 ≤ P R) (pos : 0 < P M)
    (g : ℕ → ℝ) (symm : ∀ B ⊆ U, response U P raw B = g B.card) :
    g 1 < g (U.card-1) := by
  obtain ⟨B, sub, card, i, bi, mi, hit⟩ := missingWitness U M three non proper
  have t := strictGrowth U B M i P nn proper.1 pos bi mi hit
  rw [symm _ (singleton_subset_iff.mpr (sub bi)), symm B sub, card_singleton, card] at t
  exact t

end MaskSTAR
