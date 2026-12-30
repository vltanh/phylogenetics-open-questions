module

public import AugistLikelihood.DrawDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace AugistLikelihood

variable {C : Type*} [Fintype C] [Nonempty C]

omit [Nonempty C] in
lemma le_peak (a : C → ℝ) (i : C) : a i ≤ scorePeak a :=
  le_csSup (Set.finite_range a).bddAbove ⟨i,rfl⟩

omit [Fintype C] in
lemma peak_le (a : C → ℝ) (r : ℝ) (h : ∀ i, a i ≤ r) : scorePeak a ≤ r := by
  apply csSup_le (Set.range_nonempty a)
  rintro _ ⟨i,rfl⟩
  exact h i

lemma peak_witness (a : C → ℝ) : ∃ i, a i = scorePeak a := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ a univ_nonempty
  exact ⟨i, le_antisymm (le_peak a i) (peak_le a _ fun j => hi j (mem_univ _))⟩

omit [Nonempty C] in
lemma nonpositive_zero (a : C → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hz : ¬ 0 < scorePeak a) : a = fun _ => 0 :=
  funext fun i => le_antisymm ((le_peak a i).trans (le_of_not_gt hz)) (ha i)

lemma peak_div (a : C → ℝ) (r : ℝ) (hr : 0 < r) :
    scorePeak (fun i => a i / r) = scorePeak a / r := by
  obtain ⟨i,hi⟩ := peak_witness a
  apply le_antisymm (peak_le _ _ fun j => div_le_div_of_nonneg_right (le_peak _ _) hr.le)
  rw [← hi]
  exact le_peak (fun i => a i / r) i

lemma normalize_div (a : C → ℝ) (r : ℝ) (hr : 0 < r) :
    normalize (fun i => a i / r) = normalize a := by
  funext i
  unfold normalize
  rw [peak_div a r hr, div_div_div_cancel_right₀ hr.ne']

/-- `thm:projective` Normalization commutes with pointwise multiplication up to the final scaling. -/
theorem normalizeProduct {C : Type*} [Fintype C] [Nonempty C]
    (a b : C → ℝ) (ha : ∀ c, 0 ≤ a c) (hb : ∀ c, 0 ≤ b c) :
    normalize (multiply (normalize a) (normalize b)) =
      normalize (multiply a b) := by
  by_cases hua : 0 < scorePeak a
  · by_cases hub : 0 < scorePeak b
    · have he : multiply (normalize a) (normalize b) =
          fun i => multiply a b i / (scorePeak a * scorePeak b) := by
        funext i
        exact div_mul_div_comm _ _ _ _
      rw [he, normalize_div _ _ (mul_pos hua hub)]
    rw [nonpositive_zero b hb hub]
    unfold normalize multiply
    simp
  rw [nonpositive_zero a ha hua]
  unfold normalize multiply
  simp

variable {T : Type*} [DecidableEq T]

/-- `lem:winners` Normalization preserves feasibility and the distinct maximizing labels. -/
theorem scaleWinners (label : C → T) (a : C → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (0 < scorePeak (normalize a) ↔ 0 < scorePeak a) ∧
    winningTopologies label (normalize a) = winningTopologies label a := by
  by_cases h : 0 < scorePeak a
  · constructor
    · unfold normalize
      rw [peak_div a _ h]
      exact iff_of_true (div_pos h h) h
    · unfold winningTopologies normalize
      rw [peak_div a _ h]
      simp [div_left_inj₀ h.ne']
  rw [nonpositive_zero a ha h]
  unfold normalize
  simp

/-- `lem:ties` Distinct maximizing topologies receive unit total tie weight. -/
theorem topologyTieMass {C T : Type*} [Fintype C] [Nonempty C] [Fintype T] [DecidableEq T]
    (label : C → T) (row : C → ℝ) (hpeak : 0 < scorePeak row) :
    (∑ t, tieWeight label row t) = 1 := by
  have hn : (winningTopologies label row).Nonempty := by
    obtain ⟨i,hi,_⟩ : ∃ i, row i = scorePeak row ∧ 0 < row i := by
      obtain ⟨i,h⟩ := peak_witness row
      exact ⟨i,h,h.symm ▸ hpeak⟩
    exact ⟨label i, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
  have h₀ : ((winningTopologies label row).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_pos.mpr hn)).ne'
  unfold tieWeight
  rw [← sum_filter]
  simp [h₀]

end AugistLikelihood
