module
public import PairedMetricRooting.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

open MeasureTheory

private lemma rectangle_mass (μ ν : Measure ℝ) [IsProbabilityMeasure ν] (s t : Set ℝ) :
    (μ.prod ν).real (s ×ˢ t) = μ.real s * ν.real t := by
  rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

private lemma off_second_atom (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (δ C : ℝ) (hC : 0 ≤ C)
    (bν : ∀ a b : ℝ, a ≤ b → ν.real (Set.Icc a b \ {δ}) ≤ C * (b-a))
    (a b : ℝ) (le : a ≤ b) :
    (μ.prod ν).real {z : ℝ × ℝ | z.1 - z.2 ∈ Set.Icc a b ∧ z.2 ≠ δ} ≤ C * (b-a) := by
  let S := {z : ℝ × ℝ | z.1 - z.2 ∈ Set.Icc a b ∧ z.2 ≠ δ}
  have meas : MeasurableSet S := by
    have sub : Measurable (fun z : ℝ × ℝ => z.1 - z.2) := measurable_fst.sub measurable_snd
    exact (measurableSet_Icc.preimage sub).diff ((measurableSet_singleton δ).preimage measurable_snd)
  have nn := mul_nonneg hC (sub_nonneg.mpr le)
  apply ENNReal.toReal_le_of_le_ofReal nn
  rw [Measure.prod_apply meas]
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (C * (b-a)) ∂μ := by
      apply lintegral_mono
      intro x
      apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) nn).mpr
      have sub : Prod.mk x ⁻¹' S ⊆ Set.Icc (x-b) (x-a) \ {δ} := by
        rintro y ⟨⟨h₁,h₂⟩,ne⟩
        exact ⟨⟨by linarith, by linarith⟩,ne⟩
      exact (measureReal_mono sub).trans ((bν (x-b) (x-a) (by linarith)).trans_eq (by ring))
    _ = _ := by simp

theorem paired_product (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (δ p C : ℝ) (hC : 0 ≤ C)
    (aμ : μ.real {δ} = p) (aν : ν.real {δ} = p)
    (bμ : ∀ a b : ℝ, a ≤ b → μ.real (Set.Icc a b \ {δ}) ≤ C * (b-a))
    (bν : ∀ a b : ℝ, a ≤ b → ν.real (Set.Icc a b \ {δ}) ≤ C * (b-a)) :
    (μ.prod ν).real {z : ℝ × ℝ | z.1 - z.2 = 0} = p^2 ∧
    ∀ a b : ℝ, a ≤ b →
      (μ.prod ν).real {z : ℝ × ℝ | z.1 - z.2 ∈ Set.Icc a b} ≤
        (if a ≤ 0 ∧ 0 ≤ b then p^2 else 0) + (1+p) * C * (b-a) := by
  have pair : (μ.prod ν).real ({δ} ×ˢ {δ} : Set (ℝ × ℝ)) = p^2 := by
    rw [rectangle_mass, aμ, aν, sq]
  have bound (a b : ℝ) (le : a ≤ b) :
      (μ.prod ν).real {z : ℝ × ℝ | z.1 - z.2 ∈ Set.Icc a b} ≤
        (if a ≤ 0 ∧ 0 ≤ b then p^2 else 0) + (1+p) * C * (b-a) := by
    let S := {z : ℝ × ℝ | z.1 - z.2 ∈ Set.Icc a b ∧ z.2 ≠ δ}
    let T := (Set.Icc (a+δ) (b+δ) \ {δ}) ×ˢ ({δ} : Set ℝ)
    let A : Set (ℝ × ℝ) := if a ≤ 0 ∧ 0 ≤ b then {δ} ×ˢ {δ} else ∅
    have massA : (μ.prod ν).real A = if a ≤ 0 ∧ 0 ≤ b then p^2 else 0 := by
      unfold A
      split
      · exact pair
      · exact measureReal_empty
    have massT : (μ.prod ν).real T ≤ p * (C * (b-a)) := by
      have hp : 0 ≤ p := aν ▸ measureReal_nonneg
      unfold T
      rw [rectangle_mass, aν, mul_comm]
      exact mul_le_mul_of_nonneg_left ((bμ _ _ (add_le_add_left le δ)).trans_eq (by ring)) hp
    have sub : {z : ℝ × ℝ | z.1 - z.2 ∈ Set.Icc a b} ⊆ A ∪ (S ∪ T) := by
      rintro ⟨x,y⟩ ⟨lo,hi⟩
      by_cases ey : y = δ
      · subst y
        by_cases ex : x = δ
        · subst x
          have h : a ≤ 0 ∧ 0 ≤ b := ⟨by linarith,by linarith⟩
          left
          rw [show A = {δ} ×ˢ {δ} from ite_eq_left h]
          exact ⟨rfl,rfl⟩
        · exact .inr (.inr ⟨⟨⟨by linarith,by linarith⟩,ex⟩,rfl⟩)
      · exact .inr (.inl ⟨⟨lo,hi⟩,ey⟩)
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    rw [massA]
    apply add_le_add_right
    refine (measureReal_union_le S T).trans ?_
    exact (add_le_add (off_second_atom μ ν δ C hC bν a b le) massT).trans_eq (by ring)
  refine ⟨le_antisymm ?_ ?_, bound⟩
  · simpa using bound 0 0 le_rfl
  · rw [← pair]
    refine measureReal_mono ?_
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact sub_eq_zero.mpr ((show x = δ from hx).trans (show y = δ from hy).symm)

end PairedMetricRooting
