module
public import LocalAlignmentRegions.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {k : ℕ}

theorem listed (p : Fin k × Fin k) : p ∈ pairs k ↔ p.1 ≤ p.2 := by
  obtain ⟨a,b⟩ := p
  simp [pairs, List.mem_flatMap]

theorem distinct (k : ℕ) : (pairs k).Nodup := by
  rw [pairs, List.nodup_flatMap]
  constructor
  · intro i _
    apply List.Nodup.map (by intro a b h; exact congrArg Prod.snd h)
    exact (List.nodup_finRange k).filter _
  · apply List.Pairwise.imp _ (List.nodup_finRange k)
    intro i j ne
    apply List.disjoint_left.mpr
    rintro ⟨a,b⟩ h e
    simp at h e
    grind

theorem numPairs (k : ℕ) : (pairs k).length = k * (k+1) / 2 := by
  let t := (pairs k).toFinset
  let r := t.image Prod.swap
  have cardT : t.card = (pairs k).length := List.toFinset_card_of_nodup (distinct k)
  have cardR : r.card = t.card := card_image_of_injective _ Prod.swap_injective
  have tmem (a b : Fin k) : (a,b) ∈ t ↔ a ≤ b := by simp [t, listed]
  have rmem (a b : Fin k) : (a,b) ∈ r ↔ b ≤ a := by
    simp [r, mem_image, Prod.exists, tmem]
  have both : t ∩ r = univ.image (fun i : Fin k => (i,i)) := by
    ext ⟨a,b⟩
    simp [tmem, rmem]
    exact le_antisymm_iff.symm.trans (by simp)
  have either : t ∪ r = univ := by
    ext ⟨a,b⟩
    simp [tmem, rmem, le_total]
  have sum := card_union_add_card_inter t r
  rw [both, either, card_image_of_injective _ (by intro a b h; exact congrArg Prod.fst h),
    cardR, cardT] at sum
  simp at sum
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem marker_length (xs : List (Fin k)) :
    (withMarkers xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => simp [withMarkers]
  | cons i xs ih =>
    simp [withMarkers] at ih ⊢
    omega

theorem input_lengths (k : ℕ) :
    (pairs k).length = k * (k + 1) / 2 ∧
    (leftWord k).length = 2 * (pairs k).length + 1 ∧
    (rightWord k).length = 2 * (pairs k).length + 1 := by
  exact ⟨numPairs k, by simp [leftWord, marker_length], by simp [rightWord, marker_length]⟩

end LocalAlignmentRegions
