module

public import BirthDeathDiversity.QuadratureDefs
public import Mathlib.Order.Interval.Set.Union
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory Set
open scoped BigOperators

theorem binMass_nonneg (μ : Measure ℝ) (cut : ℕ → ℝ) (i : ℕ) :
    0 ≤ binMass μ cut i := measureReal_nonneg

theorem binMass_le_max {μ : Measure ℝ} {cut : ℕ → ℝ} {m i : ℕ} (hi : i < m) :
    binMass μ cut i ≤ maxBinMass μ cut m := by
  have hm : 0 < m := by omega
  simpa only [maxBinMass, dif_pos hm] using
    Finset.le_sup' (binMass μ cut) (Finset.mem_range.mpr hi)

theorem maxBinMass_nonneg (μ : Measure ℝ) (cut : ℕ → ℝ) (m : ℕ) :
    0 ≤ maxBinMass μ cut m := by
  by_cases hm : 0 < m
  · exact (binMass_nonneg μ cut 0).trans (binMass_le_max hm)
  · simp [maxBinMass, hm]

theorem grid_cell_subset {cut : ℕ → ℝ} (hcut : Monotone cut) {m i : ℕ}
    (hi : i < m) : Ioc (cut i) (cut (i + 1)) ⊆ Ioc (cut 0) (cut m) := by
  intro x hx
  exact ⟨lt_of_le_of_lt (hcut (Nat.zero_le i)) hx.1,
    hx.2.trans (hcut (by omega : i + 1 ≤ m))⟩

theorem grid_union {cut : ℕ → ℝ} (hcut : Monotone cut) (m : ℕ) :
    (⋃ i ∈ Finset.range m, Ioc (cut i) (cut (i + 1))) = Ioc (cut 0) (cut m) := by
  apply Subset.antisymm
  · intro x hx
    rcases mem_iUnion.mp hx with ⟨i, hx⟩
    rcases mem_iUnion.mp hx with ⟨hi, hx⟩
    exact grid_cell_subset hcut (Finset.mem_range.mp hi) hx
  · exact Ioc_subset_biUnion_Ioc m cut

theorem grid_cells_disjoint {cut : ℕ → ℝ} (hcut : Monotone cut) (m : ℕ) :
    Set.Pairwise (↑(Finset.range m) : Set ℕ)
      (fun i j => Disjoint (Ioc (cut i) (cut (i + 1)))
        (Ioc (cut j) (cut (j + 1)))) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Ioc_disjoint_Ioc_of_le (hcut (by omega : i + 1 ≤ j))
  · exact (Ioc_disjoint_Ioc_of_le (hcut (by omega : j + 1 ≤ i))).symm

theorem grid_integral_eq_sum {μ : Measure ℝ} {cut : ℕ → ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hcut : Monotone cut) (hint : IntegrableOn f (Ioc (cut 0) (cut m)) μ) :
    (∫ x in Ioc (cut 0) (cut m), f x ∂μ) =
      ∑ i ∈ Finset.range m, ∫ x in Ioc (cut i) (cut (i + 1)), f x ∂μ := by
  have h := integral_biUnion_finset (μ := μ) (f := f) (Finset.range m)
    (s := fun i => Ioc (cut i) (cut (i + 1)))
    (fun _ _ => measurableSet_Ioc) (grid_cells_disjoint hcut m)
    (fun i hi => hint.mono_set (grid_cell_subset hcut (Finset.mem_range.mp hi)))
  simpa only [grid_union hcut m] using h

/-- Real integral bounds are derived from the actual disjoint interval partition. -/
theorem quadrature_bracket {μ : Measure ℝ} [IsFiniteMeasure μ]
    {cut : ℕ → ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hcut : Monotone cut) (hf : AntitoneOn f (Icc (cut 0) (cut m)))
    (hint : IntegrableOn f (Ioc (cut 0) (cut m)) μ) :
    lowerQuadrature μ cut m f ≤ ∫ x in Ioc (cut 0) (cut m), f x ∂μ ∧
      (∫ x in Ioc (cut 0) (cut m), f x ∂μ) ≤ upperQuadrature μ cut m f := by
  rw [grid_integral_eq_sum hcut hint]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hs := grid_cell_subset hcut him
    have hiend : cut (i + 1) ∈ Icc (cut 0) (cut m) :=
      ⟨hcut (Nat.zero_le _), hcut (by omega : i + 1 ≤ m)⟩
    have hconst : IntegrableOn (fun _ : ℝ => f (cut (i + 1)))
        (Ioc (cut i) (cut (i + 1))) μ := integrableOn_const (measure_ne_top _ _)
    have h := setIntegral_mono_on hconst (hint.mono_set hs) measurableSet_Ioc
      (fun x hx => hf ⟨(hs hx).1.le, (hs hx).2⟩ hiend hx.2)
    simpa only [setIntegral_const, smul_eq_mul, binMass] using h
  · apply Finset.sum_le_sum
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hs := grid_cell_subset hcut him
    have histart : cut i ∈ Icc (cut 0) (cut m) :=
      ⟨hcut (Nat.zero_le _), hcut (Nat.le_of_lt him)⟩
    have hconst : IntegrableOn (fun _ : ℝ => f (cut i))
        (Ioc (cut i) (cut (i + 1))) μ := integrableOn_const (measure_ne_top _ _)
    have h := setIntegral_mono_on (hint.mono_set hs) hconst measurableSet_Ioc
      (fun x hx => hf histart ⟨(hs hx).1.le, (hs hx).2⟩ hx.1.le)
    simpa only [setIntegral_const, smul_eq_mul, binMass] using h

theorem quadrature_width_identity (μ : Measure ℝ) (cut : ℕ → ℝ) (m : ℕ)
    (f : ℝ → ℝ) :
    upperQuadrature μ cut m f - lowerQuadrature μ cut m f =
      ∑ i ∈ Finset.range m, binMass μ cut i * (f (cut i) - f (cut (i + 1))) := by
  simp only [upperQuadrature, lowerQuadrature, mul_sub, Finset.sum_sub_distrib]

/-- A uniform cell-mass bound controls the entire quadrature width by telescoping. -/
theorem quadrature_width_bound {μ : Measure ℝ} {cut : ℕ → ℝ} {m : ℕ}
    {f : ℝ → ℝ} {ε : ℝ} (hcut : Monotone cut)
    (hf : AntitoneOn f (Icc (cut 0) (cut m)))
    (hmass : ∀ i < m, binMass μ cut i ≤ ε) :
    upperQuadrature μ cut m f - lowerQuadrature μ cut m f ≤
      ε * (f (cut 0) - f (cut m)) := by
  rw [quadrature_width_identity]
  calc
    (∑ i ∈ Finset.range m, binMass μ cut i * (f (cut i) - f (cut (i + 1)))) ≤
        ∑ i ∈ Finset.range m, ε * (f (cut i) - f (cut (i + 1))) := by
      apply Finset.sum_le_sum
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      have hi0 : cut i ∈ Icc (cut 0) (cut m) :=
        ⟨hcut (Nat.zero_le _), hcut (Nat.le_of_lt him)⟩
      have hi1 : cut (i + 1) ∈ Icc (cut 0) (cut m) :=
        ⟨hcut (Nat.zero_le _), hcut (by omega : i + 1 ≤ m)⟩
      exact mul_le_mul_of_nonneg_right (hmass i him)
        (sub_nonneg.mpr (hf hi0 hi1 (hcut (Nat.le_succ i))))
    _ = ε * (f (cut 0) - f (cut m)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']

theorem quadrature_width_le_max {μ : Measure ℝ} {cut : ℕ → ℝ} {m : ℕ}
    {f : ℝ → ℝ} (hcut : Monotone cut) (hf : AntitoneOn f (Icc (cut 0) (cut m)))
    (hf0 : f (cut 0) ≤ 1) (hfm : 0 ≤ f (cut m)) :
    upperQuadrature μ cut m f - lowerQuadrature μ cut m f ≤ maxBinMass μ cut m := by
  have h := quadrature_width_bound (μ := μ) (ε := maxBinMass μ cut m)
    hcut hf (fun _ hi => binMass_le_max hi)
  have hvariation : f (cut 0) - f (cut m) ≤ 1 := by linarith
  exact h.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hvariation (maxBinMass_nonneg μ cut m))

/-- Full-probability version: the cover hypothesis is an almost-everywhere
support statement, not an assumed numerical integral estimate. -/
theorem probability_quadrature_enclosure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {cut : ℕ → ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hcut : Monotone cut) (hf : AntitoneOn f (Icc (cut 0) (cut m)))
    (hint : Integrable f μ) (hcover : ∀ᵐ x ∂μ, x ∈ Ioc (cut 0) (cut m))
    (hf0 : f (cut 0) ≤ 1) (hfm : 0 ≤ f (cut m)) :
    lowerQuadrature μ cut m f ≤ ∫ x, f x ∂μ ∧
      (∫ x, f x ∂μ) ≤ upperQuadrature μ cut m f ∧
      upperQuadrature μ cut m f - lowerQuadrature μ cut m f ≤ maxBinMass μ cut m := by
  rw [integral_eq_setIntegral hcover f]
  have h := quadrature_bracket hcut hf hint.integrableOn
  exact ⟨h.1, h.2, quadrature_width_le_max hcut hf hf0 hfm⟩

end BirthDeathDiversity
