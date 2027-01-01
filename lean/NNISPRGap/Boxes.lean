module

public import NNISPRGap.Profile

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem box_legal {E : Type} {a b : E → ℝ} {r : ℝ} (ha : legal a)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ box a r) :
    legal b ∧ ∀ e c, r * change (a e) c ≤ change (b e) c := by
  have hlo (e : E) : r * a e ≤ b e := hb.1 e
  have hhi (e : E) : b e ≤ r * a e + (1 - r) * (3/4) := hb.2 e
  constructor
  · intro e
    refine ⟨(mul_nonneg hr.1 (ha e).1).trans (hlo e), ?_⟩
    linarith only [hhi e, mul_le_mul_of_nonneg_left (ha e).2 hr.1]
  · intro e c
    unfold change
    split
    · linarith only [hr.2, hhi e]
    · linarith only [hlo e]

theorem floor_legal {E : Type} {a : E → ℝ} {δ : ℝ} (ha : legal a)
    (hδ : δ ∈ Set.Icc (0:ℝ) (3/4)) :
    legal (floorAt a δ) ∧ ∀ e c, (1-δ) * change (a e) c ≤ change (floorAt a δ e) c := by
  constructor
  · intro e
    exact ⟨(ha e).1.trans (le_max_left _ _), max_le (ha e).2 hδ.2⟩
  · intro e c
    have hl := (ha e).1
    have hu := (ha e).2
    have hd : 1 - δ ≤ 1 := by linarith only [hδ.1]
    unfold change floorAt
    split
    · rcases le_total (a e) δ with h | h
      · rw [max_eq_right h]
        exact mul_le_of_le_one_right (by linarith only [hδ.2]) (by linarith only [hl])
      · rw [max_eq_left h]
        exact mul_le_of_le_one_left (by linarith only [hu]) hd
    · exact (mul_le_of_le_one_left (by positivity) hd).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))

/-- **Equation 9** (`eq:box`). Integrated weight compared with a maximizing fit by a box of prior mass. -/
theorem compare_integral {E X : Type} [Fintype E] [Fintype X] {N : ℕ}
    (f : Report E X) (d : Fin N → X) {μ : Measure (E → ℝ)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, legal a) {r v : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ a, legal a → v ≤ μ.real (box a r)) :
    v * r ^ (Fintype.card E * N) * peak f d ≤ integrated f d μ ∧
      integrated f d μ ≤ peak f d := by
  obtain ⟨⟨a, ha, hmax⟩, hupper⟩ := profile_max f d
  have hint : Integrable (likelihood f d) μ := by
    apply Integrable.of_bound (likelihood_continuous f d).aestronglyMeasurable 1
    refine hμ.mono fun b hb => ?_
    obtain ⟨hp, hu⟩ := likelihood_range f d hb
    rwa [Real.norm_eq_abs, abs_of_nonneg hp]
  constructor
  · have hm : MeasurableSet (box a r) := measurableSet_Icc
    let c := r ^ (Fintype.card E * N) * peak f d
    have hc : 0 ≤ c := mul_nonneg (pow_nonneg hr.1 _) (hmax ▸ (likelihood_range f d ha).1)
    rw [mul_assoc]
    calc
      _ ≤ μ.real (box a r) * c := mul_le_mul_of_nonneg_right (hv a ha) hc
      _ = ∫ b, (box a r).indicator (fun _ => c) b ∂μ := by
        rw [integral_indicator_const c hm, smul_eq_mul]
      _ ≤ integrated f d μ := by
        apply integral_mono_ae ((integrable_const c).indicator hm) hint
        refine hμ.mono fun b hb => ?_
        by_cases hbox : b ∈ box a r
        · rw [Set.indicator_of_mem hbox]
          unfold c
          rw [← hmax]
          exact compare_fit ha f d hr.1 (box_legal ha hr hbox).2
        · rw [Set.indicator_of_notMem hbox]
          exact (likelihood_range f d hb).1
  · calc
      _ ≤ ∫ _ : E → ℝ, peak f d ∂μ :=
        integral_mono_ae hint (integrable_const _) (hμ.mono hupper)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]

end NNISPRGap
