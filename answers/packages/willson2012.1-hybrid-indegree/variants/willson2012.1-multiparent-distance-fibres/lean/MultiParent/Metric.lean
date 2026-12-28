module

public import MultiParent.Decode

@[expose] public section
namespace MultiParent

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem twice_bound (p x y : ℝ) (hp : 0 < p) :
    2 * (p * x) ≤ p * y ↔ 2 * x ≤ y := by
  rw [mul_left_comm, mul_le_mul_iff_right₀ hp]

theorem feasible_of_metric (M : AttachmentParameters I) (hM : MetricScaffold M)
    (p : I → ℝ) (hp : Law p) (C : Finset I) (b : I → ℝ)
    (hc : ∀ i ∈ C, M.pendant i = b i) :
    Feasible (attachmentData p M) C b p := by
  have hw := weighted_pendant_data M hM.diag p hp
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [attachmentData]
  · intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · simp only [attachmentData, ite_eq_right hij, ite_eq_right (Ne.symm hij), hM.symm j i]
      ring
  · intro i j
    by_cases hij : i = j
    · subst j
      simp only [attachmentData, ↓reduceIte]
      linarith [hM.depth i, hM.pendant i]
    · simp only [attachmentData, ite_eq_right hij]
      linarith [hM.outer i j]
  · rw [affine_child_data M hM.diag p hp]
    exact hM.child
  · intro i hi
    rw [hw, hc i hi]
  · intro i
    rw [hw]
    exact mul_nonneg (hp.pos i).le (hM.pendant i)
  · intro i
    rw [hw, mul_le_mul_iff_right₀ (hp.pos i)]
    exact le_add_of_nonneg_left (hM.depth i)
  · intro i j hij
    rw [hw, twice_bound _ _ _ (hp.pos i)]
    simp only [attachmentData, ite_eq_right hij]
    linarith [hM.side i j]
  · intro i j k hij hik hjk
    rw [hw, twice_bound _ _ _ (hp.pos i)]
    simp only [attachmentData, ite_eq_right hij, ite_eq_right hik, ite_eq_right hjk]
    linarith [hM.triangle i j k]

theorem metric_of_feasible (M : AttachmentParameters I) (hd : ∀ i, M.cross i i = 0)
    (p : I → ℝ) (C : Finset I) (b : I → ℝ)
    (hf : Feasible (attachmentData p M) C b p) :
    MetricScaffold M ∧ (∀ i ∈ C, M.pendant i = b i) := by
  have hw := weighted_pendant_data M hd p hf.law
  have hs (i j : I) : M.cross i j = M.cross j i := by
    by_cases hij : i = j
    · subst j
      rfl
    · have h := hf.symm i j
      simp only [attachmentData, ite_eq_right hij, ite_eq_right (Ne.symm hij)] at h
      linarith
  have hr (i j : I) : M.depth j ≤ M.depth i + M.cross i j := by
    by_cases hij : i = j
    · subst j
      simp [hd]
    · have h := hf.side i j hij
      rw [hw, twice_bound _ _ _ (hf.law.pos i)] at h
      simp only [attachmentData, ite_eq_right hij] at h
      linarith
  have hn (i j : I) : 0 ≤ M.cross i j := by
    linarith [hr i j, hr j i, hs i j]
  have hdpt (i : I) : 0 ≤ M.depth i := by
    have h := hf.depth i
    rw [hw, mul_le_mul_iff_right₀ (hf.law.pos i)] at h
    simp only [attachmentData] at h
    linarith
  refine ⟨⟨hdpt, ?_, ?_, hd, hs, hn, ?_, hr, ?_⟩, ?_⟩
  · intro i
    have h := hf.pendant i
    rw [hw, mul_nonneg_iff_of_pos_left (hf.law.pos i)] at h
    exact h
  · rw [← affine_child_data M hd p hf.law]
    exact hf.child
  · intro i j
    by_cases hij : i = j
    · subst j
      rw [hd]
      exact add_nonneg (hdpt i) (hdpt i)
    · have h := hf.outer i j
      simp only [attachmentData, ite_eq_right hij] at h
      linarith
  · intro i j k
    by_cases hij : i = j
    · subst j
      simp [hd]
    by_cases hik : i = k
    · subst k
      simp [hd, hs j i]
    by_cases hjk : j = k
    · subst k
      rw [hd]
      exact add_nonneg (hn i j) (hn i j)
    have h := hf.triangle i j k hij hik hjk
    rw [hw, twice_bound _ _ _ (hf.law.pos i)] at h
    simp only [attachmentData, ite_eq_right hij, ite_eq_right hik, ite_eq_right hjk] at h
    linarith
  · intro i hi
    have h := hf.marked i hi
    rw [hw] at h
    exact mul_left_cancel₀ (hf.law.pos i).ne' h

/-- Exact inverse image of arbitrary data in the pseudometric attachment model. -/
theorem metric_fiber (D : AttachmentData I) (C : Finset I) (b p : I → ℝ)
    (M : AttachmentParameters I) :
    (Law p ∧ MetricScaffold M ∧ (∀ i ∈ C, M.pendant i = b i) ∧ attachmentData p M = D) ↔
      (Feasible D C b p ∧ M = decode p D) := by
  constructor
  · rintro ⟨hp,hM,hc,rfl⟩
    exact ⟨feasible_of_metric M hM p hp C b hc,
      decode_inverse p hp.sum (fun i => (hp.pos i).ne') M hM.diag⟩
  · rintro ⟨hf,rfl⟩
    have he := decode_data p hf.law.sum (fun i => (hf.law.pos i).ne') D hf.diag
    obtain ⟨hM,hc⟩ := metric_of_feasible _ (decode_diagonal p D) p C b (he.symm ▸ hf)
    exact ⟨hf.law, hM, hc, he⟩

theorem metric_image (D : AttachmentData I) (C : Finset I) (b : I → ℝ) :
    (∃ p M, Law p ∧ MetricScaffold M ∧ (∀ i ∈ C, M.pendant i = b i) ∧ attachmentData p M = D) ↔
      ∃ p, Feasible D C b p := by
  constructor
  · rintro ⟨p,M,h⟩
    exact ⟨p, ((metric_fiber D C b p M).mp h).1⟩
  · rintro ⟨p,h⟩
    exact ⟨p, decode p D, (metric_fiber D C b p _).mpr ⟨h,rfl⟩⟩

end

end MultiParent
