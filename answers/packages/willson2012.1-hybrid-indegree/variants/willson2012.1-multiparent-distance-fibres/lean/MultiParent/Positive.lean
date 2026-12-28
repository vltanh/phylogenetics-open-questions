module

public import MultiParent.Core
public import MultiParent.Segment

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem affine_child_eq (D : AttachmentData I) (p : I → ℝ)
    (hn : ∀ i, p i ≠ 0) : affineChild D p = recoverAttachmentChild p D := by
  unfold affineChild
  simp_rw [weighted_pendant_eq _ p hn]
  rfl

theorem graft_interior (K : Core I) (a b p : I → ℝ) (c : ℝ) (C : Finset I)
    (z : I → ℝ) (h : PositiveGraft C z p a b c) :
    Interior (attachmentData p (graft K a b c)) C z (fun i => a i + b i) p := by
  have hd := graft_diagonal K a b c
  have hw (i : I) : weightedPendant (attachmentData p (graft K a b c)) p i =
      p i * b i := weighted_pendant_data _ hd p h.law i
  refine ⟨⟨h.law.sum,?_⟩,h.law.pos,?_,?_,?_⟩
  · intro i hi
    rw [hw, h.marked i hi]
  · rw [affine_child_data _ hd p h.law]
    exact h.child
  · intro i
    rw [hw]
    exact mul_pos (h.law.pos i) (h.pendant i)
  · intro i
    rw [hw, mul_lt_mul_iff_right₀ (h.law.pos i)]
    exact lt_add_of_pos_left _ (h.arm i)

omit [DecidableEq I] in
theorem interior_graft (D : AttachmentData I) (C : Finset I) (z u q : I → ℝ)
    (h : Interior D C z u q) :
    PositiveGraft C z q (armLength D u q) (recoverPendant q D) (recoverAttachmentChild q D) := by
  have hn : ∀ i, q i ≠ 0 := fun i => (h.pos i).ne'
  have hw := weighted_pendant_eq D q hn
  refine ⟨⟨h.pos,h.calibration.sum⟩,?_,?_,?_,?_⟩
  · intro i
    have hi := h.arm i
    rw [hw, mul_lt_mul_iff_right₀ (h.pos i)] at hi
    exact sub_pos.mpr hi
  · intro i
    have hi := h.pendant i
    rw [hw, mul_pos_iff_of_pos_left (h.pos i)] at hi
    exact hi
  · rw [← affine_child_eq D q hn]
    exact h.child
  · intro i hi
    have heq := h.calibration.marked i hi
    rw [hw] at heq
    exact mul_left_cancel₀ (hn i) heq

/-- Every interior law realizes the full observation on the specified core. -/
theorem interior_realization (D : AttachmentData I) (K : Core I) (a b p : I → ℝ) (c : ℝ)
    (C : Finset I) (z q : I → ℝ) (h : attachmentData p (graft K a b c) = D)
    (hq : Interior D C z (fun i => a i + b i) q) :
    PositiveGraft C z q (armLength D (fun i => a i + b i) q)
      (recoverPendant q D) (recoverAttachmentChild q D) ∧
    attachmentData q (graft K (armLength D (fun i => a i + b i) q)
      (recoverPendant q D) (recoverAttachmentChild q D)) = D := by
  refine ⟨interior_graft _ _ _ _ _ hq,?_⟩
  rw [← decode_graft D K a b p q c h]
  exact decode_data q hq.calibration.sum (fun i => (hq.pos i).ne') D
    (by intro i; rw [← h]; simp [attachmentData])

theorem positive_graft_fiber (D : AttachmentData I) (K : Core I)
    (a b p x y q : I → ℝ) (c e : ℝ) (C : Finset I) (z : I → ℝ)
    (h : attachmentData p (graft K a b c) = D) :
    (PositiveGraft C z q x y e ∧ attachmentData q (graft K x y e) = D) ↔
      (Interior D C z (fun i => a i + b i) q ∧
       x = armLength D (fun i => a i + b i) q ∧
       y = recoverPendant q D ∧ e = recoverAttachmentChild q D) := by
  constructor
  · rintro ⟨hp,he⟩
    have hu := graft_totals K a b p x y q c e (h.trans he.symm)
    have hn : ∀ i, q i ≠ 0 := fun i => (hp.law.pos i).ne'
    have hd := graft_diagonal K x y e
    have hy (i : I) : recoverPendant q D i = y i := by
      rw [← he]
      exact scaffold_pendant_inverse q hp.law.sum hn _ hd i
    refine ⟨?_,?_,(funext hy).symm,?_⟩
    · simp_rw [hu, ← he]
      exact graft_interior K x y q e C z hp
    · funext i
      simp only [armLength, hy, hu, add_sub_cancel_right]
    · rw [← he]
      exact (scaffold_child_inverse q hp.law.sum hn _ hd).symm
  · rintro ⟨hq,rfl,rfl,rfl⟩
    exact interior_realization D K a b p c C z q h hq

end

end MultiParent
