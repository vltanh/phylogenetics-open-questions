module

public import MultiParent.MetricDefs
public import MultiParent.Scaffold

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem decode_diagonal (p : I → ℝ) (D : AttachmentData I) (i : I) :
    (decode p D).cross i i = 0 := by simp [decode]

theorem decode_anchor (p : I → ℝ) (D : AttachmentData I) :
    (attachmentData p (decode p D)).rootAnchor = D.rootAnchor := by
  funext i
  simp [attachmentData, decode]

theorem decode_pair (p : I → ℝ) (D : AttachmentData I)
    (hd : ∀ i, D.anchorPair i i = 0) :
    (attachmentData p (decode p D)).anchorPair = D.anchorPair := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [attachmentData, hd]
  · simp only [attachmentData, decode, ite_eq_right h]
    ring

theorem decode_hybrid (p : I → ℝ) (D : AttachmentData I) :
    (attachmentData p (decode p D)).rootHybrid = D.rootHybrid := by
  simp only [attachmentData, decode, recoverAttachmentChild, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Every signed input with zero pair diagonal has a preimage for every
normalized law with nonzero entries. -/
theorem decode_data (p : I → ℝ) (hs : ∑ i, p i = 1) (hn : ∀ i, p i ≠ 0)
    (D : AttachmentData I) (hd : ∀ i, D.anchorPair i i = 0) :
    attachmentData p (decode p D) = D := by
  refine AttachmentData.ext (decode_anchor p D) (decode_hybrid p D) (decode_pair p D hd) ?_
  funext i
  have h := scaffold_pendant_inverse p hs hn (decode p D) (decode_diagonal p D) i
  change recoverPendant p (attachmentData p (decode p D)) i = recoverPendant p D i at h
  unfold recoverPendant at h
  rw [decode_pair p D hd, decode_hybrid p D, decode_anchor p D] at h
  have he := (div_left_inj₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (hn i))).mp h
  linarith only [he]

theorem decode_inverse (p : I → ℝ) (hs : ∑ i, p i = 1) (hn : ∀ i, p i ≠ 0)
    (M : AttachmentParameters I) (hd : ∀ i, M.cross i i = 0) :
    M = decode p (attachmentData p M) := by
  apply scaffold_identifiable p hs hn M _ hd (decode_diagonal p _)
  exact (decode_data p hs hn _ (by intro i; simp [attachmentData])).symm

omit [DecidableEq I] in
theorem weighted_pendant_eq (D : AttachmentData I) (p : I → ℝ)
    (hn : ∀ i, p i ≠ 0) (i : I) :
    weightedPendant D p i = p i * recoverPendant p D i := by
  unfold weightedPendant recoverPendant
  have hi := hn i
  field_simp

theorem weighted_pendant_data (M : AttachmentParameters I) (hd : ∀ i, M.cross i i = 0)
    (p : I → ℝ) (hp : Law p) (i : I) :
    weightedPendant (attachmentData p M) p i = p i * M.pendant i := by
  have hn : ∀ i, p i ≠ 0 := fun i => (hp.pos i).ne'
  rw [weighted_pendant_eq _ p hn, scaffold_pendant_inverse p hp.sum hn M hd]

theorem affine_child_data (M : AttachmentParameters I) (hd : ∀ i, M.cross i i = 0)
    (p : I → ℝ) (hp : Law p) :
    affineChild (attachmentData p M) p = M.child := by
  have hn : ∀ i, p i ≠ 0 := fun i => (hp.pos i).ne'
  unfold affineChild
  simp_rw [weighted_pendant_eq _ p hn]
  exact scaffold_child_inverse p hp.sum hn M hd

end

end MultiParent
