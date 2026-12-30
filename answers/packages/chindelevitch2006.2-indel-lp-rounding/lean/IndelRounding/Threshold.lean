module
public import IndelRounding.Charges

public section

namespace IndelRounding

open MeasureTheory
open scoped ENNReal

theorem threshold_admissible (P : Instance) (Q : Fractional P) (hQ : Q.Base)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : Admissible P (thresholdAssignment Q t) := by
  obtain ⟨_, leaf, forced, _, _⟩ := hQ
  have ht0 := ht.1
  have ht1 := ht.2
  constructor
  · intro v i hv hi
    unfold thresholdAssignment
    rw [leaf v i hv hi]
    cases P.observations v i <;> simp [bit, ht0.not_ge, ht1]
  · intro v i hi
    unfold thresholdAssignment
    simp [forced v i hi, ht1]

theorem threshold_cost_expectation (P : Instance) (Q : Fractional P) (hQ : Q.Base) :
    let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    Integrable (fun t : ℝ => mismatchUpperCost P (thresholdAssignment Q t)) μ ∧
      (∫ t : ℝ, mismatchUpperCost P (thresholdAssignment Q t) ∂μ) ≤ fractionalMismatchCharge Q := by
  classical
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  change Integrable _ μ ∧ (∫ t, mismatchUpperCost P (thresholdAssignment Q t) ∂μ) ≤ _
  have : IsFiniteMeasure μ := by
    apply (isFiniteMeasure_restrict).mpr
    simp [Real.volume_Ioc]
  let term (e : Fin P.tree.order × Fin P.tree.order) (d : Direction)
      (i : Site P.width) (t : ℝ) :=
    if RealSite i ∧ mismatch d (thresholdAssignment Q t e.1 i) (thresholdAssignment Q t e.2 i)
    then P.slope e d + P.opening e d else 0
  let lower (e : Fin P.tree.order × Fin P.tree.order) (d : Direction) (i : Site P.width) :=
    Q.x (if d then e.2 else e.1) i
  let upper (e : Fin P.tree.order × Fin P.tree.order) (d : Direction) (i : Site P.width) :=
    Q.x (if d then e.1 else e.2) i
  have indicator (e : Fin P.tree.order × Fin P.tree.order) (d : Direction) (i : Site P.width)
      (hi : RealSite i) :
      term e d i = (Set.Ioc (lower e d i) (upper e d i)).indicator
        (fun _ => P.slope e d + P.opening e d) := by
    ext t
    cases d <;>
      simp [term, hi, thresholdAssignment, mismatch, lower, upper, Set.indicator, not_le,
        and_comm]
  have term_integrable (e : Fin P.tree.order × Fin P.tree.order) (d : Direction) (i : Site P.width) :
      Integrable (term e d i) μ := by
    by_cases hi : RealSite i
    · rw [indicator e d i hi]
      exact (integrable_const _).indicator measurableSet_Ioc
    · simp [term, hi]
  have estimate (e : Fin P.tree.order × Fin P.tree.order) (he : e ∈ P.tree.edges)
      (d : Direction) (i : Site P.width) :
      (∫ t, term e d i t ∂μ) ≤
        if RealSite i then (P.slope e d + P.opening e d) * Q.u e d i else 0 := by
    by_cases hi : RealSite i
    · rw [ite_eq_left hi, indicator e d i hi, integral_indicator_const _ measurableSet_Ioc,
        measureReal_restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr
          (Set.Ioc_subset_Ioc (hQ.1 _ _).1 (hQ.1 _ _).2)]
      rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal', smul_eq_mul, mul_comm]
      have h := mismatch_capacity P Q hQ e he i
      have h' : max (upper e d i - lower e d i) 0 ≤ Q.u e d i := by
        cases d
        · exact h.1
        · exact h.2
      exact mul_le_mul_of_nonneg_left h' (add_nonneg (P.slope_nonneg e d) (P.opening_nonneg e d))
    · simp [term, hi]
  have integrable_dir (e : Fin P.tree.order × Fin P.tree.order) (d : Direction) :
      Integrable (fun t => ∑ i : Site P.width, term e d i t) μ :=
    integrable_finsetSum _ fun i _ => term_integrable e d i
  have integrable_edge (e : Fin P.tree.order × Fin P.tree.order) :
      Integrable (fun t => ∑ d : Direction, ∑ i : Site P.width, term e d i t) μ :=
    integrable_finsetSum _ fun d _ => integrable_dir e d
  constructor
  · exact integrable_finsetSum _ fun e _ => integrable_edge e
  · change (∫ t, ∑ e ∈ P.tree.edges, ∑ d : Direction, ∑ i : Site P.width, term e d i t ∂μ) ≤ _
    rw [integral_finsetSum _ (fun e _ => integrable_edge e)]
    apply Finset.sum_le_sum
    intro e he
    rw [integral_finsetSum _ (fun d _ => integrable_dir e d)]
    apply Finset.sum_le_sum
    intro d _
    rw [integral_finsetSum _ (fun i _ => term_integrable e d i)]
    exact Finset.sum_le_sum fun i _ => estimate e he d i

theorem threshold_bound (P : Instance) (hL : 0 < P.width)
    (Q : Fractional P) (hQ : Q.Corrected) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, Admissible P (thresholdAssignment Q t) ∧
      extensionCost P (thresholdAssignment Q t) ≤ (P.width : ℝ) * Q.objective := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let f (t : ℝ) := mismatchUpperCost P (thresholdAssignment Q t)
  let c := (P.width : ℝ) * Q.objective
  have ⟨hf, hint⟩ := threshold_cost_expectation P Q hQ.1
  have hmean : (∫ t, f t ∂μ) ≤ c := hint.trans (asymmetric_affine_charge P hL Q hQ)
  have ex : ∃ t ∈ Set.Ioc (0 : ℝ) 1, f t ≤ c := by
    by_contra! no
    have hlarge : ∀ᵐ t ∂μ, c < f t :=
      (ae_restrict_mem measurableSet_Ioc).mono no
    have hmass : μ Set.univ = 1 := by
      simp [μ, Real.volume_Ioc]
    have : IsFiniteMeasure μ := ⟨by rw [hmass]; simp⟩
    have hpos : 0 < μ (Function.support fun t => f t - c) := by
      have supp : Function.support (fun t => f t-c) =ᵐ[μ] (Set.univ : Set ℝ) := by
        filter_upwards [hlarge] with t ht
        simp [Function.mem_support, sub_ne_zero.mpr ht.ne']
      rw [measure_congr supp, hmass]
      simp
    have pos := (integral_pos_iff_support_of_nonneg_ae (hlarge.mono fun _ ht => sub_nonneg.mpr ht.le)
      ((show Integrable f μ from hf).sub (integrable_const c))).mpr hpos
    rw [integral_sub (show Integrable f μ from hf) (integrable_const c), integral_const,
      Measure.real, hmass, ENNReal.toReal_one, one_smul] at pos
    exact (not_lt_of_ge hmean) (sub_pos.mp pos)
  obtain ⟨t, ht, hc⟩ := ex
  exact ⟨t, ht, threshold_admissible P Q hQ.1 t ht, (mismatch_upper_cost P _).trans hc⟩

theorem finite_threshold_levels (P : Instance) (Q : Fractional P)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ u ∈ thresholdLevels Q, thresholdAssignment Q u = thresholdAssignment Q t := by
  let levels := (thresholdLevels Q).filter (t ≤ ·)
  have ne : levels.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨?_, ht.2⟩⟩
    simp [thresholdLevels]
  let u := levels.min' ne
  have hu : u ∈ levels := Finset.min'_mem _ _
  refine ⟨u, (Finset.mem_filter.mp hu).1, ?_⟩
  funext v i
  have eq : (u ≤ Q.x v i) ↔ t ≤ Q.x v i := by
    constructor
    · exact fun h => (Finset.mem_filter.mp hu).2.trans h
    · intro h
      have hx : Q.x v i ∈ thresholdLevels Q := by
        apply Finset.mem_insert_of_mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(v,i), Finset.mem_univ _, rfl⟩,
          ht.1.trans_le h⟩
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, h⟩)
  simp [thresholdAssignment, eq]

theorem finite_threshold_bound (P : Instance) (hL : 0 < P.width)
    (Q : Fractional P) (hQ : Q.Corrected) :
    ∃ t ∈ thresholdLevels Q, Admissible P (thresholdAssignment Q t) ∧
      extensionCost P (thresholdAssignment Q t) ≤ (P.width : ℝ) * Q.objective := by
  obtain ⟨t, ht, hab, hc⟩ := threshold_bound P hL Q hQ
  obtain ⟨u, hu, hEq⟩ := finite_threshold_levels P Q t ht
  exact ⟨u, hu, hEq ▸ hab, hEq ▸ hc⟩

end IndelRounding
