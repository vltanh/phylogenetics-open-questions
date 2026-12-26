module

public import DisplayedAssignment.TripletDefs

@[expose] public noncomputable section

namespace DisplayedAssignment
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

private lemma guide_tail {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ)
    (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hr : ∀ i ω, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (g : ℝ) (hg : ∀ i, (∫ ω, X i ω ∂μ) = g) (d : ℝ) (hd : 0 ≤ d) :
    μ.real {ω | d ≤ (∑ i, X i ω) - n*g} ≤ Real.exp (-d^2 / (2*n)) ∧
    μ.real {ω | d ≤ n*g - (∑ i, X i ω)} ≤ Real.exp (-d^2 / (2*n)) := by
  have hc := hi.comp (γ := fun _ => ℝ) (fun _ x => x-g) (fun _ => measurable_id.sub_const _)
  have hm (i : Fin n) (_ : i ∈ univ) :
      HasSubgaussianMGF (fun ω => X i ω - g) 1 μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hx i).aemeasurable (.of_forall (hr i))
    have hn : ((‖(1:ℝ)-(-1)‖₊/2)^2 : ℝ≥0) = 1 := by
      ext
      norm_num [Real.norm_eq_abs]
    rw [hg, hn] at h
    exact h
  have h := HasSubgaussianMGF.sum_of_iIndepFun hc (c := fun _ => 1) hm
  constructor
  · simpa [sum_sub_distrib] using h.measure_ge_le hd
  simpa [sum_sub_distrib] using h.neg.measure_ge_le hd

theorem score_edits {n t : ℕ} (X Y : Fin n → ℝ)
    (hx : ∀ i, X i ∈ Set.Icc (-1 : ℝ) 1) (hy : ∀ i, Y i ∈ Set.Icc (-1 : ℝ) 1)
    (he : (univ.filter fun i => X i ≠ Y i).card ≤ t) :
    |(∑ i, Y i) - ∑ i, X i| ≤ 2*t := by
  let S := univ.filter fun i => X i ≠ Y i
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |Y i - X i| := abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ S, |Y i - X i| := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro i hi h
      have hp : X i = Y i := Classical.byContradiction fun hne => h (mem_filter.mpr ⟨hi,hne⟩)
      simp [hp]
    _ ≤ ∑ _ ∈ S, (2:ℝ) := by
      apply sum_le_sum
      intro i _
      exact abs_le.mpr ⟨by linarith [(hy i).1,(hx i).2],by linarith [(hx i).1,(hy i).2]⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by norm_num)

theorem robust_guides {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Bool → Fin n → Ω → ℝ) (hx : ∀ b i, Measurable (X b i))
    (hi : ∀ b, iIndepFun (X b) μ) (hr : ∀ b i ω, X b i ω ∈ Set.Icc (-1 : ℝ) 1)
    (g : Bool → ℝ) (hg : ∀ b i, (∫ ω, X b i ω ∂μ) = g b)
    (t : ℕ) (Y : Bool → Ω → ℝ) (hy : ∀ b ω, |Y b ω - ∑ i, X b i ω| ≤ 2*t)
    (d r : ℝ) (hd : 0 ≤ d) (hr' : 0 ≤ r) :
    ((∃ b, g b ≤ 0) →
      μ.real {ω | ∀ b, 2*t+d ≤ Y b ω} ≤ Real.exp (-d^2/(2*n))) ∧
    ((∀ b, 4*t+d+r ≤ n*g b) →
      μ.real {ω | ¬∀ b, 2*t+d ≤ Y b ω} ≤ 2 * Real.exp (-r^2/(2*n))) := by
  have hp : 0 < (n : ℝ) := by positivity
  constructor
  · rintro ⟨b,hb⟩
    refine le_trans (measureReal_mono ?_) (guide_tail μ (X b) (hx b) (hi b) (hr b)
      (g b) (hg b) d hd).1
    intro ω hω
    change d ≤ (∑ i, X b i ω) - n*g b
    have he : ∀ b, 2*t+d ≤ Y b ω := hω
    linarith [he b, (abs_le.mp (hy b ω)).2, mul_nonpos_of_nonneg_of_nonpos hp.le hb]
  intro h
  let bad (b : Bool) := {ω | Y b ω < 2*t+d}
  have he (b : Bool) : μ.real (bad b) ≤ Real.exp (-r^2/(2*n)) := by
    refine le_trans (measureReal_mono ?_) (guide_tail μ (X b) (hx b) (hi b) (hr b)
      (g b) (hg b) r hr').2
    intro ω hω
    change r ≤ n*g b - (∑ i, X b i ω)
    change Y b ω < 2*t+d at hω
    linarith [h b, (abs_le.mp (hy b ω)).1]
  rw [two_mul (Real.exp _)]
  refine (measureReal_mono ?_).trans ((measureReal_union_le (bad false) (bad true)).trans
    (add_le_add (he false) (he true)))
  intro ω hω
  by_contra hn'
  apply hω
  intro b
  cases b
  · exact le_of_not_gt fun h => hn' (Or.inl h)
  exact le_of_not_gt fun h => hn' (Or.inr h)

end DisplayedAssignment
