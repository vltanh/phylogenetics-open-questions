import LocusSymmetry.ExactTest

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace LocusSymmetry

/-- If the true label survives and every false label is rejected, it is the
unique surviving label. No independence or finite-space assumption is needed. -/
theorem true_label_unique_nonrejected {A : Type*}
    (p : A → ℝ) (truth : A) (alpha : ℝ)
    (htrue : alpha < p truth)
    (hwrong : ∀ a, a ≠ truth → p a ≤ alpha) :
    ∀ a, alpha < p a ↔ a = truth := by
  intro a
  constructor
  · intro ha
    by_contra hne
    exact (not_lt_of_ge (hwrong a hne)) ha
  · intro ha
    simpa only [ha] using htrue

/-- A wrong unique nonrejected label entails rejection of a true null. -/
theorem wrong_unique_implies_true_rejected {Q A : Type*}
    (p : Q → A → ℝ) (truth : Q → A) (alpha : ℝ)
    (h : ∃ q a, a ≠ truth q ∧ alpha < p q a ∧
      ∀ b, b ≠ a → p q b ≤ alpha) :
    ∃ q, p q (truth q) ≤ alpha := by
  obtain ⟨q, a, hne, _, hothers⟩ := h
  exact ⟨q, hothers (truth q) (Ne.symm hne)⟩

/-- Simultaneous control of wrong unique labels. The query tests may have
arbitrary dependence; only each true-null rejection-mass bound is used. -/
theorem wrong_unique_mass_bound {Ω Q A : Type*}
    [Fintype Ω] [Fintype Q] [Fintype A]
    (w : Ω → ℝ) (wnonneg : ∀ x, 0 ≤ w x)
    (p : Ω → Q → A → ℝ) (truth : Q → A)
    (alpha : ℝ) (_ha : 0 ≤ alpha)
    (hvalid : ∀ q, rejectionMass w (fun x => p x q (truth q)) alpha ≤ alpha) :
    (∑ x, w x * if ∃ q a, a ≠ truth q ∧ alpha < p x q a ∧
        ∀ b, b ≠ a → p x q b ≤ alpha then (1 : ℝ) else 0) ≤
      (Fintype.card Q : ℝ) * alpha := by
  classical
  have hpoint (x : Ω) :
      (if ∃ q a, a ≠ truth q ∧ alpha < p x q a ∧
          ∀ b, b ≠ a → p x q b ≤ alpha then (1 : ℝ) else 0) ≤
        ∑ q, if p x q (truth q) ≤ alpha then (1 : ℝ) else 0 := by
    have hn (q : Q) : 0 ≤ (if p x q (truth q) ≤ alpha then (1 : ℝ) else 0) := by
      split <;> norm_num
    by_cases h : ∃ q a, a ≠ truth q ∧ alpha < p x q a ∧
        ∀ b, b ≠ a → p x q b ≤ alpha
    · obtain ⟨q, hq⟩ := wrong_unique_implies_true_rejected (p x) truth alpha h
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun r : Q => if p x r (truth r) ≤ alpha then (1 : ℝ) else 0)
        (fun r _ => hn r) (Finset.mem_univ q)
      simpa only [if_pos h, if_pos hq] using hs
    · simp only [if_neg h]
      exact Finset.sum_nonneg (fun q _ => hn q)
  calc
    _ ≤ ∑ x, w x * (∑ q, if p x q (truth q) ≤ alpha then (1 : ℝ) else 0) := by
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (wnonneg x))
    _ = ∑ q, rejectionMass w (fun x => p x q (truth q)) alpha := by
      simp only [rejectionMass, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _q : Q, alpha := Finset.sum_le_sum (fun q _ => hvalid q)
    _ = (Fintype.card Q : ℝ) * alpha := by simp

end LocusSymmetry
