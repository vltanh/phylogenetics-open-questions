import CertifiedStopping.Radius

namespace CertifiedStopping
open scoped BigOperators

/-- The nth recursive object contains exactly n+1 sampled observations, with repetitions. -/
theorem sturm_weights {I : Type*} [DecidableEq I] (y : ℕ → I) (n : ℕ) (i : I) :
    ((n : ℝ) + 1) * coefficient (sturmBlend y n) i =
      ∑ k ∈ Finset.range (n + 1), (if y k = i then (1 : ℝ) else 0) := by
  induction n with
  | zero =>
    simp only [sturmBlend, coefficient, Nat.cast_zero, zero_add, one_mul,
      Finset.range_one, Finset.sum_singleton]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [sturmBlend, coefficient, reciprocalWeight, Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    have halg (A B : ℝ) :
        (((n : ℝ) + 1) + 1) * ((1 - 1 / ((n : ℝ) + 2)) * A +
          (1 / ((n : ℝ) + 2)) * B) = ((n : ℝ) + 1) * A + B := by
      field_simp [hn]
      <;> ring
    rw [halg, ih]

/-- Normalized credits agree with the online scalar bookkeeping, without retaining the path. -/
theorem sturm_credit {X I : Type*} (G : Geometry X) (p : I → X) (y : ℕ → I) (n : ℕ) :
    ((n : ℝ) + 1) * credit G p (sturmBlend y n) = accumulatedCredit G p y n := by
  induction n with
  | zero => simp [sturmBlend, credit, accumulatedCredit]
  | succ n ih =>
    simp only [sturmBlend, credit, center, reciprocalWeight, accumulatedCredit,
      Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    have halg (A D : ℝ) :
        (((n : ℝ) + 1) + 1) * ((1 - 1 / ((n : ℝ) + 2)) * A +
          (1 / ((n : ℝ) + 2)) * 0 +
          (1 / ((n : ℝ) + 2)) * (1 - 1 / ((n : ℝ) + 2)) * D) =
        ((n : ℝ) + 1) * A + (((n : ℝ) + 1) / ((n : ℝ) + 2)) * D := by
      field_simp [hn]
      <;> ring
    rw [halg, ih]

/-- The certificate specializes to the actual inductive-mean recursion for any finite path. -/
theorem sturm_certified_distance {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (y : ℕ → I) (n : ℕ)
    (π : I → I → ℝ) (hπ : IsCoupling P (blendLaw P.point (sturmBlend y n)) π)
    (b : X) (hb : IsMean G.dist P b) (W : ℝ)
    (hW : transportCost G.dist P (blendLaw P.point (sturmBlend y n)) π ≤ W) :
    G.dist (center G P.point (sturmBlend y n)) b ≤
      certificateRadius (gap G P.point (sturmBlend y n)) W := by
  exact certified_distance G P hP P.point (sturmBlend y n) π hπ b hb W hW

end CertifiedStopping
