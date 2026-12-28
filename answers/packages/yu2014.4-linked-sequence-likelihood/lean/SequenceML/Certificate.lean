module

public import SequenceML.Variation

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

/-- `lem:certificate` A nonnegative expansion of the slack in coordinates and complements bounds the score. -/
theorem Proof.upper_certificate {I P : Type} [Fintype I] [Fintype P] (p : Poly P)
    (b : ℚ) (a : I → ℚ) (m k : I → P → ℕ) (r : ∀ i, 0 ≤ a i)
    (h : MvPolynomial.C b - p = ∑ i, MvPolynomial.C (a i) *
      ∏ v, (MvPolynomial.X v ^ m i v) * (1 - MvPolynomial.X v) ^ k i v)
    (x : P → ℝ) (c : cube x) : evaluate x p ≤ b := by
  apply sub_nonneg.mp
  rw [← evaluate_C x b, ← map_sub, h, map_sum]
  refine sum_nonneg fun i _ => ?_
  rw [map_mul, evaluate_C, map_prod]
  refine mul_nonneg (by exact_mod_cast r i) (prod_nonneg fun v _ => ?_)
  simp only [map_mul, map_pow, map_sub, map_one, evaluate_X]
  exact mul_nonneg (pow_nonneg (c v).1 _) (pow_nonneg (sub_nonneg.mpr (c v).2) _)

end
end SequenceML
