module
public import MaskSTAR.Contrast
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MaskSTAR
open Finset
open scoped Classical

variable {α : Type} [DecidableEq α]

theorem positive (U S : Finset α) (P : Finset α → ℝ)
    (nn : ∀ M ⊆ U, 0 ≤ P M) (full : 0 < P U) (sub : S ⊆ U) :
    0 < inc U P S := by
  apply sum_pos'
  · intro M hm
    split
    · exact nn _ (mem_powerset.mp hm)
    exact le_rfl
  exact ⟨U, mem_powerset.mpr (Subset.refl _), by simpa [sub] using full⟩

theorem sumVisible (U B : Finset α) (P f : Finset α → ℝ) :
    response U P (fun _ R => ∑ S ∈ R.powerset, f S) B =
      ∑ S ∈ B.powerset, inc U P S * f S := by
  have h (M : Finset α) :
      (B ∩ M).powerset = B.powerset.filter (fun S => S ⊆ M) := by
    ext S
    simp
  unfold response inc
  simp_rw [h, sum_filter, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro M _
  split <;> simp_all only [mul_zero, zero_mul]

theorem inversion (B : Finset α) :
    (∑ S ∈ B.powerset, if S = ∅ then 0 else -(-1:ℝ)^S.card) = target 1 B := by
  rcases B.eq_empty_or_nonempty with e|ne
  · simp [e, target]
  calc
    _ = -alt B (target 1) := by
      rw [alt, ← sum_neg_distrib]
      apply sum_congr rfl
      intro S _
      by_cases hs : S = ∅ <;> simp [target, hs]
    _ = _ := by simp [targetAlt B ne, target, ne.ne_empty]

theorem unbiased (U : Finset α) (P : Finset α → ℝ)
    (nn : ∀ M ⊆ U, 0 ≤ P M) (full : 0 < P U) (B : Finset α) (sub : B ⊆ U) :
    response U P (fun _ => corrected U P) B = target 1 B := by
  unfold corrected
  rw [sumVisible, ← inversion]
  apply sum_congr rfl
  intro S hS
  have hp := positive U S P nn full ((mem_powerset.mp hS).trans sub)
  by_cases h : S = ∅
  · simp [h]
  simp only [ite_eq_right h]
  field_simp

theorem fullIff (U : Finset α) (hu : U.Nonempty) (P : Finset α → ℝ)
    (nn : ∀ M ⊆ U, 0 ≤ P M) :
    (∃ w, ∀ B ⊆ U, response U P w B = target 1 B) ↔ 0 < P U := by
  constructor
  · rintro ⟨w, eq⟩
    have h := complete U hu P w 1 eq
    apply lt_of_le_of_ne (nn U (Subset.refl _))
    intro e
    rw [← e, zero_mul] at h
    norm_num at h
  exact fun full => ⟨_, unbiased U P nn full⟩

theorem uniqueness (U : Finset α) (P : Finset α → ℝ)
    (nn : ∀ M ⊆ U, 0 ≤ P M) (full : 0 < P U) (w : Finset α → ℝ)
    (eq : ∀ B ⊆ U, response U P (fun _ => w) B = target 1 B)
    (B : Finset α) (sub : B ⊆ U) : w B = corrected U P B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have z := (eq B sub).trans (unbiased U P nn full B sub).symm
    have h : inc U P B * (w B - corrected U P B) = 0 := by
      rw [← sub_eq_zero.mpr z]
      unfold inc response
      rw [sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro M _
      by_cases s : B ⊆ M
      · simp [s, mul_sub]
      have lt : B ∩ M ⊂ B := ⟨inter_subset_left,
        fun k => s (k.trans inter_subset_right)⟩
      simp [s, ih (B ∩ M) lt (inter_subset_left.trans sub)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (positive U B P nn full sub).ne')

end MaskSTAR
