module

public import LocusQuartets.Defs

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Menu

open MeasureTheory
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) (Y : Ω → Report k)
    (hm : ∀ r, MeasurableSet {ω | ω ∈ E ∧ Y ω = r})

include hm

private theorem by_value (P : Report k → Prop) :
    μ.real {ω | ω ∈ E ∧ P (Y ω)} =
      ∑ r, if P r then μ.real {ω | ω ∈ E ∧ Y ω = r} else 0 := by
  let S (r : Report k) := {ω | ω ∈ E ∧ Y ω = r ∧ P r}
  have hS : ∀ r, MeasurableSet (S r) := by
    intro r
    by_cases h : P r
    · simpa [S,h] using hm r
    · simp [S,h]
  have hd : Pairwise (fun a b => Disjoint (S a) (S b)) := by
    intro a b h
    exact Set.disjoint_left.mpr fun _ hx hy => h (hx.2.1.symm.trans hy.2.1)
  have hu : {ω | ω ∈ E ∧ P (Y ω)} = ⋃ r, S r := by ext; simp [S]
  rw [hu, measureReal_iUnion_fintype hd hS]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : P r <;> simp [S,h]

/-- A finite report has a single conditional distribution on each event, valid for
every test on the report. A null event contributes zero irrespective of the menu. -/
theorem of_event :
    ∃ d : Menu k, ∀ (g : Report k → ℝ) (A : Set ℝ),
      μ.real {ω | ω ∈ E ∧ g (Y ω) ∈ A} =
        μ.real E * ∑ r, d.mass r * A.indicator (1 : ℝ → ℝ) (g r) := by
  by_cases hz : μ.real E = 0
  · let u : Report k := ⟨0,0,0⟩
    refine ⟨⟨fun r => if r = u then 1 else 0,fun _ => by split <;> norm_num,by simp⟩,?_⟩
    intro g A
    rw [hz,zero_mul]
    exact measureReal_mono_null (fun _ h => h.1) hz
  have ht : ∑ r, μ.real {ω | ω ∈ E ∧ Y ω = r} = μ.real E := by
    simpa using (by_value μ E Y hm (fun _ => True)).symm
  let d : Menu k :=
    ⟨fun r => μ.real {ω | ω ∈ E ∧ Y ω = r} / μ.real E,
      fun _ => div_nonneg measureReal_nonneg measureReal_nonneg,
      by rw [← Finset.sum_div,ht,div_self hz]⟩
  refine ⟨d,fun g A => ?_⟩
  rw [by_value μ E Y hm (fun r => g r ∈ A), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : g r ∈ A
  · simp [h,d,mul_div_cancel₀ _ hz]
  · simp [h]

/-- The conditional report gives the event probabilities of the score difference. -/
theorem run_of_event :
    ∃ d : Menu k, ∀ A : Set ℝ, μ.real {ω | ω ∈ E ∧ (Y ω).diff ∈ A} =
      μ.real E * d.run (A.indicator 1) := by
  obtain ⟨d,hd⟩ := of_event μ E Y hm
  exact ⟨d,hd Report.diff⟩

/-- Equality of the conditional laws of the cyclic differences permits a uniformly
rotated report, including when several different root inputs occur on the same event. -/
theorem cycle_of_event
    (hc : ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | ω ∈ E ∧ (Y ω).diff ∈ A} =
        μ.real {ω | ω ∈ E ∧ ((Y ω).xz.val : ℝ) - (Y ω).xw.val ∈ A} ∧
      μ.real {ω | ω ∈ E ∧ (Y ω).diff ∈ A} =
        μ.real {ω | ω ∈ E ∧ ((Y ω).xw.val : ℝ) - (Y ω).xy.val ∈ A}) :
    ∃ d : Menu k, ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | ω ∈ E ∧ (Y ω).diff ∈ A} = μ.real E * d.cycle (A.indicator 1) := by
  obtain ⟨d,hd⟩ := of_event μ E Y hm
  refine ⟨d,fun A hA => ?_⟩
  have h₁ := hd Report.diff A
  have h₂ := (hc A hA).1.trans (hd (fun r => (r.xz.val : ℝ) - r.xw.val) A)
  have h₃ := (hc A hA).2.trans (hd (fun r => (r.xw.val : ℝ) - r.xy.val) A)
  simp only [cycle, ← Finset.sum_div,mul_add, Finset.sum_add_distrib,
    ← mul_div_assoc,Report.diff] at h₁ h₂ h₃ ⊢
  linarith

end LocusQuartets.Menu
