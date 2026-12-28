module

public import MultiParent.CoreDefs
public import MultiParent.Metric
public import MultiParent.Witness

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem graft_diagonal (K : Core I) (a b : I → ℝ) (c : ℝ) (i : I) :
    (graft K a b c).cross i i = 0 := by simp [graft]

omit [Fintype I] in
theorem graft_metric (K : Core I) (hK : MetricScaffold (ground K)) (a b : I → ℝ)
    (c : ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c) :
    MetricScaffold (graft K a b c) := by
  have hs (i j : I) : (graft K a b c).cross i j = (graft K a b c).cross j i := by
    by_cases hij : i = j
    · subst j
      rfl
    · have h : K.cross i j = K.cross j i := hK.symm i j
      simp only [graft, ite_eq_right hij, ite_eq_right (Ne.symm hij), h]
      ring
  have hn (i j : I) : 0 ≤ (graft K a b c).cross i j := by
    by_cases hij : i = j
    · subst j
      rw [graft_diagonal]
    · simp only [graft, ite_eq_right hij]
      exact add_nonneg (add_nonneg (ha i) (hK.nonneg i j)) (ha j)
  have hd (i : I) : 0 ≤ (graft K a b c).depth i := add_nonneg (hK.depth i) (ha i)
  refine ⟨hd,hb,hc,graft_diagonal K a b c,hs,hn,?_,?_,?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      rw [graft_diagonal]
      exact add_nonneg (hd i) (hd i)
    have h : K.cross i j ≤ K.height i + K.height j := hK.outer i j
    simp only [graft, ite_eq_right hij]
    linarith
  · intro i j
    by_cases hij : i = j
    · subst j
      simp [graft_diagonal]
    have h : K.height j ≤ K.height i + K.cross i j := hK.side i j
    simp only [graft, ite_eq_right hij]
    linarith [ha i]
  · intro i j k
    by_cases hij : i = j
    · subst j
      simp [graft_diagonal]
    by_cases hik : i = k
    · subst k
      simp [graft_diagonal, hs j i]
    by_cases hjk : j = k
    · subst k
      rw [graft_diagonal]
      exact add_nonneg (hn i j) (hn i j)
    have h : K.cross j k ≤ K.cross i j + K.cross i k := hK.triangle i j k
    simp only [graft, ite_eq_right hij, ite_eq_right hik, ite_eq_right hjk]
    linarith [ha i]

theorem graft_totals (K : Core I) (a b p x z q : I → ℝ) (c e : ℝ)
    (h : attachmentData p (graft K a b c) = attachmentData q (graft K x z e)) :
    ∀ i, a i + b i = x i + z i := by
  intro i
  have hi := congrFun (congrArg AttachmentData.rootAnchor h) i
  simp only [attachmentData, graft] at hi
  linarith

/-- Once the arm base is fixed, decoding moves length only between each arm
and its private pendant, and adjusts the child length. -/
theorem decode_graft (D : AttachmentData I) (K : Core I) (a b p q : I → ℝ) (c : ℝ)
    (h : attachmentData p (graft K a b c) = D) :
    decode q D = graft K (armLength D (fun i => a i + b i) q)
      (recoverPendant q D) (recoverAttachmentChild q D) := by
  subst D
  apply AttachmentParameters.ext
  · funext i
    simp only [decode, graft, armLength, attachmentData]
    ring
  · funext i j
    by_cases hij : i = j
    · subst j
      simp [decode, graft]
    · simp only [decode, graft, armLength, attachmentData, ite_eq_right hij]
      ring
  · rfl
  · rfl

/-- All pseudometric realizations retain the same arm bases when each has a fork. -/
theorem forked_bound (K : Core I) (hk : Forked K) (a b p q : I → ℝ) (c : ℝ)
    (N : AttachmentParameters I) (hn : MetricScaffold N)
    (h : attachmentData p (graft K a b c) = attachmentData q N) (i : I) :
    N.pendant i ≤ a i + b i := by
  obtain ⟨j, hij, hj⟩ := hk i
  have hi := congrFun (congrArg AttachmentData.rootAnchor h) i
  have hr := congrFun (congrArg AttachmentData.rootAnchor h) j
  have hs := congrFun (congrFun (congrArg AttachmentData.anchorPair h) i) j
  simp only [attachmentData, graft, ite_eq_right hij] at hi hr hs
  linarith only [hi, hr, hs, hj, hn.side i j]

theorem forked_lift (D : AttachmentData I) (K : Core I) (hk : Forked K)
    (a b p q : I → ℝ) (c : ℝ) (C : Finset I) (z : I → ℝ)
    (h : attachmentData p (graft K a b c) = D) (hf : Feasible D C z q) :
    ∃ x y e, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ 0 ≤ e ∧
      (∀ i ∈ C, y i = z i) ∧ decode q D = graft K x y e ∧
      attachmentData q (graft K x y e) = D := by
  obtain ⟨_,hm,hz,hd⟩ := (metric_fiber D C z q _).mpr ⟨hf,rfl⟩
  have he := decode_graft D K a b p q c h
  refine ⟨_,_,_,?_,hm.pendant,hm.child,hz,he,he ▸ hd⟩
  intro i
  exact sub_nonneg.mpr (forked_bound K hk a b p q c _ hm (h.trans hd.symm) i)

theorem forked_unique (K L : Core I) (hk : Forked K) (hl : Forked L)
    (a b p x z q : I → ℝ) (c e : ℝ)
    (hK : MetricScaffold (ground K)) (hL : MetricScaffold (ground L))
    (h : attachmentData p (graft K a b c) = attachmentData q (graft L x z e)) :
    K = L ∧ ∀ i, a i + b i = x i + z i := by
  have bound (U V : Core I) (hu : Forked U) (f g l m r s : I → ℝ) (d t : ℝ)
      (hv : MetricScaffold (ground V))
      (he : attachmentData r (graft U f g d) = attachmentData s (graft V l m t))
      (i : I) : l i + m i ≤ f i + g i := by
    obtain ⟨j,hij,hj⟩ := hu i
    have hside : V.height j ≤ V.height i + V.cross i j := hv.side i j
    have hi := congrFun (congrArg AttachmentData.rootAnchor he) i
    have hr := congrFun (congrArg AttachmentData.rootAnchor he) j
    have hs := congrFun (congrFun (congrArg AttachmentData.anchorPair he) i) j
    simp only [attachmentData, graft, ite_eq_right hij] at hi hr hs
    linarith only [hi, hr, hs, hj, hside]
  have he (i : I) : a i + b i = x i + z i :=
    le_antisymm (bound L K hl x z a b q p e c hK h.symm i)
      (bound K L hk a b x z p q c e hL h i)
  refine ⟨?_,he⟩
  apply Core.ext
  · funext i
    have hi := congrFun (congrArg AttachmentData.rootAnchor h) i
    simp only [attachmentData, graft] at hi
    linarith [he i]
  · funext i j
    by_cases hij : i = j
    · subst j
      exact (hK.diag i).trans (hL.diag i).symm
    · have hs := congrFun (congrFun (congrArg AttachmentData.anchorPair h) i) j
      simp only [attachmentData, graft, ite_eq_right hij] at hs
      linarith [he i, he j]

end

end MultiParent
