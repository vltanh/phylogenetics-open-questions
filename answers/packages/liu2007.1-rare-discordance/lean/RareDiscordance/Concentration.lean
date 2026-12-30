module

public import RareDiscordance.Channels

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


open ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {n : ℕ}

/-- `lem:deviation` Independent bounded scores have a one-sided Hoeffding bound. -/
theorem lower_deviation (X : Fin n → Ω → ℝ) (a b m d : ℝ) (hn : 0 < n)
    (hab : a < b) (hd : 0 ≤ d) (hi : iIndepFun X μ)
    (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ w ∂μ, X i w ∈ Set.Icc a b)
    (he : ∀ i, m ≤ ∫ w, X i w ∂μ) :
    μ.real {w | ∑ i, X i w ≤ n * (m - d)} ≤
      Real.exp (-2 * n * d ^ 2 / (b - a) ^ 2) := by
  let Y := fun i w => -X i w
  let Z := fun i w => Y i w - ∫ t, Y i t ∂μ
  have hZ : iIndepFun Z μ :=
    hi.comp (fun i x => -x - ∫ t, Y i t ∂μ) (fun i => by fun_prop)
  have hg (i : Fin n) : HasSubgaussianMGF (Z i) ((‖-a - -b‖₊ / 2) ^ 2) μ := by
    refine hasSubgaussianMGF_of_mem_Icc (hm i).neg ?_
    filter_upwards [hb i] with w hw
    exact ⟨neg_le_neg hw.2,neg_le_neg hw.1⟩
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ
    (s := Finset.univ) (c := fun _ => (‖-a - -b‖₊ / 2) ^ 2)
    (fun i _ => hg i) (show 0 ≤ (n : ℝ) * d by positivity)
  have ht : (-((n : ℝ) * d) ^ 2 /
      (2 * ((∑ _i : Fin n, (‖-a - -b‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) =
      -2 * n * d ^ 2 / (b - a) ^ 2 := by
    have hw : 0 < b - a := by linarith
    simp [show -a - -b = b - a by ring, Real.norm_eq_abs, abs_of_pos hw]
    field_simp
  rw [ht] at h
  refine le_trans (measureReal_mono ?_) h
  intro w hw
  change ∑ i, X i w ≤ (n : ℝ) * (m - d) at hw
  change (n : ℝ) * d ≤ ∑ i, Z i w
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp only [Z, Y, integral_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  linarith

/-- `lem:deviation` A union bound controls simultaneous score comparisons. -/
theorem simultaneous {I : Type*} [Fintype I] (X : I → Fin n → Ω → ℝ)
    (a b d : ℝ) (m : I → ℝ) (hn : 0 < n) (hab : a < b) (hd : 0 ≤ d)
    (hi : ∀ j, iIndepFun (X j) μ) (hm : ∀ j i, AEMeasurable (X j i) μ)
    (hb : ∀ j i, ∀ᵐ w ∂μ, X j i w ∈ Set.Icc a b)
    (he : ∀ j i, m j ≤ ∫ w, X j i w ∂μ) :
    μ.real (⋃ j, {w | ∑ i, X j i w ≤ n * (m j - d)}) ≤
      Fintype.card I * Real.exp (-2 * n * d ^ 2 / (b - a) ^ 2) := by
  refine le_trans (measureReal_iUnion_fintype_le _) ?_
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    lower_deviation μ _ _ _ _ _ hn hab hd (hi j) (hm j) (hb j) (he j)
  simpa using h

/-- `thm:recovery` Simultaneous calibrated scores recover all true triple comparisons. -/
theorem triple_recovery {X T : Type*} [Fintype X] [Fintype T]
    (p : X → ℝ) (R : Fin n → X → ℝ) (f : T → X → Fin 3)
    (left right : T → Fin 3) (hne : ∀ t, left t ≠ right t)
    (u B : ℝ) (hu : u ≤ 1) (hB : B ≤ 1)
    (clean : ∀ t, ∃ x, x ≤ u ∧ marginal (f t) p = triple (left t) x)
    (rare : ∀ i, ∃ e, (0 ≤ e ∧ e ≤ B) ∧ Compatible e p (R i))
    (scores : T → Fin n → Ω → ℝ) (a b : ℝ) (hn : 0 < n) (hab : a < b)
    (gap : 0 < (1 - B) * (1 - u) - B)
    (hi : ∀ t, iIndepFun (scores t) μ) (hm : ∀ t i, AEMeasurable (scores t i) μ)
    (hb : ∀ t i, ∀ᵐ w ∂μ, scores t i w ∈ Set.Icc a b)
    (he : ∀ t i, (∫ w, scores t i w ∂μ) =
      marginal (f t) (R i) (left t) - marginal (f t) (R i) (right t)) :
    μ.real (⋃ t, {w | ∑ i, scores t i w ≤ 0}) ≤
      Fintype.card T * Real.exp (-2 * n * ((1 - B) * (1 - u) - B) ^ 2 / (b - a) ^ 2) := by
  let Δ := (1 - B) * (1 - u) - B
  have hex (t : T) (i : Fin n) : Δ ≤ ∫ w, scores t i w ∂μ := by
    obtain ⟨x, hx, h⟩ := clean t
    obtain ⟨e, he', hfit⟩ := rare i
    rw [he]
    exact triple_margin _ _ _ _ _ (hne t) _ _ _ _ ⟨hx,hu⟩ he' hB h hfit
  simpa [Δ] using simultaneous μ scores a b Δ (fun _ => Δ) hn hab gap.le hi hm hb hex

/-- `lem:deviation` The logarithmic radius gives the requested tail level. -/
theorem calibrated_radius (count n : ℕ) (η : ℝ) (hc : 0 < count) (hn : 0 < n)
    (hη : 0 < η ∧ η ≤ 1) :
    (count : ℝ) * Real.exp (-2 * n *
      (Real.sqrt (Real.log (count / η) / (2 * n))) ^ 2 / (1 - 0) ^ 2) = η := by
  have hcount : (1 : ℝ) ≤ count := by exact_mod_cast hc
  have hratio : 1 ≤ count / η := (one_le_div hη.1).mpr (hη.2.trans hcount)
  have hlog := Real.log_nonneg hratio
  rw [Real.sq_sqrt (by positivity)]
  rw [show -2 * (n : ℝ) * (Real.log (count / η) / (2 * n)) / (1 - 0) ^ 2 =
    -Real.log (count / η) by field_simp; ring, Real.exp_neg, Real.exp_log (by linarith)]
  field_simp

end RareDiscordance
