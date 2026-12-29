module

public import LogDetBound.Mixture

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix MeasureTheory
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

omit [DecidableEq ι] in
theorem positive_stationary (π : ι → ℝ) (Q : Mat ι) (hn : ∀ i, 0 ≤ π i)
    (ht : ∑ i, π i = 1) (hoff : ∀ i j, i ≠ j → 0 < Q i j)
    (he : π ᵥ* Q = 0) (j : ι) : 0 < π j := by
  by_contra! hz
  have h₀ := le_antisymm hz (hn j)
  obtain ⟨k,hk,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  have hk' : k ≠ j := by rintro rfl; exact hp h₀
  have hs : 0 < ∑ i, π i * Q i j := by
    apply Finset.sum_pos' _ ⟨k,hk,mul_pos (lt_of_le_of_ne (hn k) hp.symm) (hoff k j hk')⟩
    intro i _
    by_cases h : i = j
    · simp [h,h₀]
    exact mul_nonneg (hn i) (hoff i j h).le
  exact hs.ne' (congrFun he j)

theorem pair_row (R : Rate ι) (t : ℝ) (ht : 0 ≤ t) (i : ι) :
    ∑ j, pairSite R t i j = R.π i := by
  have hp := transition_kernel R t ht
  have hr : transition R t *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) := by
    ext j
    simpa [mulVec,dotProduct] using hp.rows j
  have hd : diagonal R.π *ᵥ (fun _ => (1 : ℝ)) = R.π := by
    ext j
    simp [mulVec_diagonal]
  have h : pairSite R t *ᵥ (fun _ => (1 : ℝ)) = R.π := by
    rw [pairSite, ← mulVec_mulVec, hr, ← mulVec_mulVec, hd, mulVec_transpose]
    exact funext hp.station
  simpa [mulVec,dotProduct] using congrFun h i

theorem conditional_rows (d : Draw ι) (k : ι) :
    ∑ l, sisterSite d k l = d.rate.π k ∧ ∑ l, crossSite d k l = d.rate.π k := by
  constructor
  · simp only [sisterSite,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    apply Eq.trans _ (selection_constant d.γ _)
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    conv_rhs => rhs; rw [← selection_constant d.γ (d.rate.π k)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, pair_row _ _ (sister_time_pos d i j).le, mul_assoc]
  · simp only [crossSite,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    apply Eq.trans _ (selection_constant d.γ _)
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, pair_row _ _ (outgroup_time_pos d i).le]

theorem cross_entry_pos (d : Draw ι) (k l : ι) : 0 < crossSite d k l := by
  simp only [crossSite, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply selection_positive _ d.probability d.complement
  exact fun i => pair_positive _ _ (outgroup_time_pos d i) k l

omit [DecidableEq ι] in
theorem entry_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → Mat ι)
    (h : ∀ ω i j, 0 < F ω i j) (hr : ∀ ω i, ∑ j, F ω i j ≤ 1)
    (i j : ι) (hm : AEMeasurable (fun ω => F ω i j) μ) :
    Integrable (fun ω => F ω i j) μ := by
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs,abs_of_pos (h ω i j)]
  exact le_trans (Finset.single_le_sum (fun k _ => (h ω i k).le) (Finset.mem_univ j))
    (hr ω i)

theorem site_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (ha : ∀ i j, AEMeasurable (fun ω => sisterSite (f ω) i j) μ)
    (hb : ∀ i j, AEMeasurable (fun ω => crossSite (f ω) i j) μ) :
    SiteIntegrable μ f := by
  have hp (ω : Ω) (i : ι) : (f ω).rate.π i ≤ 1 :=
    le_trans (Finset.single_le_sum (fun k _ => ((f ω).rate.positive k).le)
      (Finset.mem_univ i)) (f ω).rate.total.le
  have h₁ (i j : ι) := entry_integrable μ (fun ω => sisterSite (f ω))
    (fun ω => sister_entry_pos (f ω)) (fun ω k =>
      le_trans (conditional_rows _ k).1.le (hp ω k)) i j (ha i j)
  refine ⟨?_,h₁,fun i j => entry_integrable μ (fun ω => crossSite (f ω))
    (fun ω => cross_entry_pos (f ω)) (fun ω k =>
      le_trans (conditional_rows _ k).2.le (hp ω k)) i j (hb i j)⟩
  intro i
  have he : (fun ω => (f ω).rate.π i) = (fun ω => ∑ j, sisterSite (f ω) i j) :=
    funext (fun ω => (conditional_rows (f ω) i).1.symm)
  rw [he]
  exact integrable_finsetSum _ (fun j _ => h₁ i j)

theorem network_rows (μ : Measure Ω) (f : Ω → Draw ι) (h : SiteIntegrable μ f) (i : ι) :
    ∑ j, sisters μ f i j = marginal μ f i ∧ ∑ j, outgroup μ f i j = marginal μ f i := by
  simp only [sisters,outgroup,average,Matrix.of_apply,marginal]
  rw [← integral_finsetSum _ (fun j _ => h.sister i j),
    ← integral_finsetSum _ (fun j _ => h.cross i j)]
  simp only [(conditional_rows _ i).1,(conditional_rows _ i).2,and_self]

theorem network_total (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) : ∑ i, marginal μ f i = 1 := by
  unfold marginal
  rw [← integral_finsetSum _ (fun i _ => h.one i)]
  simp [(f _).rate.total]

end

end LogDetBound
