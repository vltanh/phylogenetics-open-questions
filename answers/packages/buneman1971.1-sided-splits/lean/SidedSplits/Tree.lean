module
public import SidedSplits.Cuts
import Mathlib.Tactic

@[expose] public noncomputable section

namespace SidedSplits

open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X] {D : Dissimilarity X}

theorem CompatibleSplitPseudometric.isDissimilarity
    (hD : CompatibleSplitPseudometric D) : IsDissimilarity D := by
  obtain ⟨w, hw, _, h⟩ := hD
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [h]
    refine sum_nonneg fun A _ => mul_nonneg (hw A).1 ?_
    exact ite_nonneg zero_le_one le_rfl
  · intro x
    simp [h, cut]
  · intro x y
    rw [h, h]
    refine sum_congr rfl fun A _ => ?_
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [cut, hx, hy]

namespace QuartetCuts

lemma witness (w : Finset X → ℝ) (hw : ∀ A, 0 ≤ w A)
    (h : ∀ x y, D x y = ∑ A ∈ (Finset.univ : Finset X).powerset, w A * cut A x y)
    {a b c d : X} (hlt : D a c + D b d < D a b + D c d) :
    ∃ A, 0 < w A ∧ cut A a c + cut A b d < cut A a b + cut A c d := by
  by_contra! hn
  apply not_le.mpr hlt
  simp only [h, ← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun A _ => ?_
  rcases (hw A).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (hn A hp) hp.le

omit [Fintype X] in
lemma pattern (A : Finset X) {a b c d : X}
    (h : cut A a c + cut A b d < cut A a b + cut A c d) :
    (a ∈ A ∧ b ∉ A ∧ c ∈ A ∧ d ∉ A) ∨ (a ∉ A ∧ b ∈ A ∧ c ∉ A ∧ d ∈ A) := by
  revert h
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    by_cases hc : c ∈ A <;> by_cases hd : d ∈ A <;>
    norm_num [cut, ha, hb, hc, hd]

lemma cells {A C : Finset X} {i l r o : X}
    (hi : i ∈ A) (hi' : i ∈ C) (hl : l ∈ A) (hl' : l ∉ C)
    (hr : r ∉ A) (hr' : r ∈ C) (ho : o ∉ A) (ho' : o ∉ C) :
    Crosses univ A C :=
  ⟨⟨i, mem_inter.mpr ⟨hi, hi'⟩⟩, ⟨l, mem_sdiff.mpr ⟨hl, hl'⟩⟩,
    ⟨r, mem_sdiff.mpr ⟨hr', hr⟩⟩, ⟨o, by simp [ho, ho']⟩⟩

lemma crossing {A C : Finset X} {a b c d : X}
    (hA : cut A a c + cut A b d < cut A a b + cut A c d)
    (hC : cut C a d + cut C b c < cut C a b + cut C d c) : Crosses univ A C := by
  rcases pattern A hA with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ <;>
    rcases pattern C hC with ⟨ha', hb', hd', hc'⟩ | ⟨ha', hb', hd', hc'⟩
  · exact cells ha ha' hc hc' hd hd' hb hb'
  · exact cells hc hc' ha ha' hb hb' hd hd'
  · exact cells hd hd' hb hb' ha ha' hc hc'
  · exact cells hb hb' hd hd' hc hc' ha ha'

end QuartetCuts

/-- Opposing strict inequalities require positive cuts that cross. -/
theorem CompatibleSplitPseudometric.fourPoint
    (hD : CompatibleSplitPseudometric D) : FourPoint D := by
  have hsym := hD.isDissimilarity.2.2
  obtain ⟨w, hw, hcomp, h⟩ := hD
  intro a b c d
  by_contra hn
  obtain ⟨hl, hr⟩ := max_lt_iff.mp (lt_of_not_ge hn)
  rw [hsym c d] at hr
  obtain ⟨A, ha, hA⟩ := QuartetCuts.witness w (fun S => (hw S).1) h hl
  obtain ⟨C, hc, hC⟩ := QuartetCuts.witness w (fun S => (hw S).1) h hr
  exact hcomp A C ha hc (QuartetCuts.crossing hA hC)

end SidedSplits
