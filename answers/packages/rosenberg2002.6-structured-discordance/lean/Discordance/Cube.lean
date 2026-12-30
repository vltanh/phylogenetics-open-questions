module

public import Discordance.DesignDefs
public import Discordance.Patterns

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

variable {I : Type*} [DecidableEq I] [Fintype I]

lemma diagonal_moment (z : I → ℝ) (n : I → ℕ) (i : I) :
    moment (diagonal z i) n = z i ^ n i := by
  unfold moment
  rw [prod_eq_single_of_mem i (mem_univ i) (fun j _ h => by simp [diagonal, Ne.symm h])]
  simp [diagonal]

lemma reverse_pattern (p : I → ℝ) (f : Finset I → ℝ) :
    expected p f = expected (fun i => 1 - p i) (fun A => f Aᶜ) := by
  unfold expected
  refine Fintype.sum_equiv (⟨fun A => Aᶜ, fun A => Aᶜ, compl_compl, compl_compl⟩ :
    Finset I ≃ Finset I) _ _ ?_
  intro A
  change patternMass p A * f A = patternMass (fun i => 1 - p i) Aᶜ * f Aᶜᶜ
  simp only [patternMass, ← compl_eq_univ_sdiff, compl_compl, sub_sub_cancel]
  rw [mul_comm (∏ i ∈ A, p i)]

lemma diagonal_expansion (z : I → ℝ) (f : Finset I → ℝ) (n : I → ℕ) :
    observation (diagonal z) f n =
      ∑ S, (∏ i ∈ S, (1 - z i ^ n i)) * exchangeContrast f S := by
  unfold observation exchangeContrast
  simp_rw [diagonal_moment]
  rw [reverse_pattern, expected_contrast]

/-- `prop:cube` The binary cube determines each attenuated exchange contrast. -/
theorem cube_contrast (z : I → ℝ) (f : Finset I → ℝ) (S : Finset I) :
    contrast (cube z f) S = (∏ i ∈ S, (1 - z i)) * exchangeContrast f S := by
  let c (A : Finset I) := (∏ i ∈ A, (1 - z i)) * exchangeContrast f A
  have h : cube z f = subsetSum c := by
    funext B
    unfold cube
    rw [diagonal_expansion, sum_of_subsets]
    refine sum_congr rfl fun A _ => ?_
    by_cases hm : A ⊆ B
    · rw [ite_eq_left hm]
      congr 1
      exact prod_congr rfl fun i hi => by simp [face, hm hi]
    · rw [ite_eq_right hm]
      obtain ⟨i, hi, hn⟩ := not_subset.mp hm
      rw [prod_eq_zero hi (by simp [face, hn]), zero_mul]
  rw [h, recover_contrast]

lemma remove_edges (q : Finset I → ℝ) (i : I) (B : Finset I) :
    subsetSum (fun S => if i ∈ S then 0 else contrast q S) B = q (B.erase i) := by
  rw [← recover_response q (B.erase i), sum_of_subsets, sum_of_subsets]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : i ∈ S <;> simp [subset_erase, h]

/-- `prop:cube` A nonconstant edge exists exactly when a contrast uses that coordinate. -/
theorem active_iff (q : Finset I → ℝ) (i : I) :
    active q i ↔ ∃ S, i ∈ S ∧ contrast q S ≠ 0 := by
  let d := fun S : Finset I => if i ∈ S then 0 else contrast q S
  constructor
  · rintro ⟨B, hb, hne⟩
    by_contra! hz
    have he : d = contrast q := by
      funext S
      by_cases h : i ∈ S <;> simp [d, h, hz]
    have hd : subsetSum d (insert i B) = q ((insert i B).erase i) := remove_edges _ _ _
    rw [he, recover_response, erase_insert hb] at hd
    exact hne hd
  · rintro ⟨S, hi, hn⟩
    by_contra h
    have he : subsetSum d = q := by
      funext B
      rw [show subsetSum d B = _ from remove_edges q i B]
      by_cases hb : i ∈ B
      · exact (not_ne_iff.mp (fun he => h
          ⟨B.erase i, notMem_erase _ _, by rw [insert_erase hb]; exact he⟩)).symm
      rw [erase_eq_of_notMem hb]
    have hd := recover_contrast d S
    rw [he] at hd
    exact hn (by simpa [d, hi] using hd)

end Discordance.Proof
