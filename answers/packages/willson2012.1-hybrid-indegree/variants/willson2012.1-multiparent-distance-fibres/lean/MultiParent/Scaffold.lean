module

public import MultiParent.Distances

@[expose] public section
namespace MultiParent

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem attachment_row_sum (p : I → ℝ) (hp : ∑ i, p i = 1)
    (M : AttachmentParameters I) (hd : ∀ i, M.cross i i = 0) (i : I) :
    (∑ j, p j * (attachmentData p M).anchorPair i j) =
      M.pendant i + (∑ j, p j * M.cross i j) +
        (∑ j, p j * M.pendant j) - 2 * (p i * M.pendant i) := by
  have hpoint (j : I) : p j * (attachmentData p M).anchorPair i j =
      p j * M.pendant i + p j * M.cross i j + p j * M.pendant j -
        (if j = i then 2 * (p i * M.pendant i) else 0) := by
    by_cases h : j = i
    · subst j
      simp [attachmentData, hd]
      ring
    · simp [attachmentData, h, Ne.symm h]
      ring
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [weighted_constant p hp]
  simp

/-- The local inverse holds over an arbitrary upstream distance scaffold. -/
theorem scaffold_pendant_inverse (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M : AttachmentParameters I)
    (hd : ∀ i, M.cross i i = 0) (i : I) :
    recoverPendant p (attachmentData p M) i = M.pendant i := by
  unfold recoverPendant
  rw [attachment_row_sum p hp M hd]
  simp only [attachmentData, mul_add, Finset.sum_add_distrib]
  have hni := hn i
  field_simp; ring

theorem scaffold_child_inverse (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M : AttachmentParameters I)
    (hd : ∀ i, M.cross i i = 0) :
    recoverAttachmentChild p (attachmentData p M) = M.child := by
  unfold recoverAttachmentChild
  simp_rw [scaffold_pendant_inverse p hp hn M hd]
  simp only [attachmentData, mul_add, Finset.sum_add_distrib]
  ring

/-- Known inheritance probabilities identify the whole attachment metric and its lengths. -/
theorem scaffold_identifiable (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M N : AttachmentParameters I)
    (hM : ∀ i, M.cross i i = 0) (hN : ∀ i, N.cross i i = 0)
    (hD : attachmentData p M = attachmentData p N) : M = N := by
  have hb (i : I) : M.pendant i = N.pendant i := by
    rw [← scaffold_pendant_inverse p hp hn M hM,
      ← scaffold_pendant_inverse p hp hn N hN, hD]
  have hc : M.child = N.child := by
    rw [← scaffold_child_inverse p hp hn M hM,
      ← scaffold_child_inverse p hp hn N hN, hD]
  have hr : (attachmentData p M).rootAnchor = (attachmentData p N).rootAnchor :=
    congrArg AttachmentData.rootAnchor hD
  have hpairs : (attachmentData p M).anchorPair = (attachmentData p N).anchorPair :=
    congrArg AttachmentData.anchorPair hD
  apply AttachmentParameters.ext
  · funext i
    have hi := congrFun hr i
    simp only [attachmentData, hb] at hi
    linarith
  · funext i j
    by_cases hij : i = j
    · subst j
      rw [hM, hN]
    · have hi := congrFun (congrFun hpairs i) j
      simp only [attachmentData, ite_eq_right hij, hb] at hi
      linarith
  · exact funext hb
  · exact hc

end MultiParent
