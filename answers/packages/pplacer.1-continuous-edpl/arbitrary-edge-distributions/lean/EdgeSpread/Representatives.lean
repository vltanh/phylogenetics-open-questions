import EdgeSpread.Main

open scoped BigOperators
open MeasureTheory
namespace EdgeSpread

variable {E : Type*} [Fintype E] [DecidableEq E]

lemma edge_representative_shift (c a : E → E → ℝ) (r s : E → ℝ)
    (ha : ∀ e f, e ≠ f → |a e f| ≤ 1) (e f : E) :
    |edgeDistance c a e f (r e) (r f)-edgeDistance c a e f (s e) (s f)| ≤
      |r e-s e|+|r f-s f| := by
  by_cases h : e=f
  · subst f
    simpa [edgeDistance] using
      add_nonneg (abs_nonneg (r e-s e)) (abs_nonneg (r e-s e))
  · simp only [edgeDistance,h,if_false]
    have heq : (c e f+a e f*r e+a f e*r f)-(c e f+a e f*s e+a f e*s f) =
        a e f*(r e-s e)+a f e*(r f-s f) := by ring
    rw [heq]
    calc
      _ ≤ |a e f*(r e-s e)|+|a f e*(r f-s f)| := abs_add_le _ _
      _ ≤ |r e-s e|+|r f-s f| := by
        rw [abs_mul,abs_mul]
        exact add_le_add
          (by simpa using mul_le_mul_of_nonneg_right (ha e f h) (abs_nonneg (r e-s e)))
          (by simpa using mul_le_mul_of_nonneg_right (ha f e (Ne.symm h)) (abs_nonneg (r f-s f)))

lemma weighted_pair_sum (p d : E → ℝ) :
    (∑ e, ∑ f, p e*p f*(d e+d f)) = 2*(∑ e, p e)*(∑ e, p e*d e) := by
  have ht (e f : E) : p e*p f*(d e+d f) = (p e*d e)*p f+p e*(p f*d f) := by ring
  simp_rw [ht]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- A certified comparison with arbitrary per-edge representatives, including
maximum-likelihood attachment points.  Tree cross-distance slopes are ±1. -/
theorem representative_error (c a : E → E → ℝ) (μ : E → Measure ℝ)
    (p r : E → ℝ) (hp : ∀ e, 0 ≤ p e) (hpsum : ∑ e, p e = 1)
    (ha : ∀ e f, e ≠ f → |a e f| ≤ 1) :
    |meanDistance c a μ p-representativeDistance c a p r| ≤
      2*∑ e, p e*|mean (μ e)-r e| := by
  have hd : meanDistance c a μ p-representativeDistance c a p r =
      ∑ e, ∑ f, p e*p f *
        (edgeDistance c a e f (mean (μ e)) (mean (μ f))-edgeDistance c a e f (r e) (r f)) := by
    simp only [meanDistance,representativeDistance,mul_sub,Finset.sum_sub_distrib]
  rw [hd]
  calc
    _ ≤ ∑ e, |∑ f, p e*p f *
        (edgeDistance c a e f (mean (μ e)) (mean (μ f))-edgeDistance c a e f (r e) (r f))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, ∑ f, p e*p f *
        |edgeDistance c a e f (mean (μ e)) (mean (μ f))-edgeDistance c a e f (r e) (r f)| := by
      apply Finset.sum_le_sum
      intro e he
      calc
        _ ≤ ∑ f, |p e*p f *
          (edgeDistance c a e f (mean (μ e)) (mean (μ f))-edgeDistance c a e f (r e) (r f))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro f hf
          rw [abs_mul,abs_of_nonneg (mul_nonneg (hp e) (hp f))]
    _ ≤ ∑ e, ∑ f, p e*p f*(|mean (μ e)-r e|+|mean (μ f)-r f|) := by
      apply Finset.sum_le_sum
      intro e he
      apply Finset.sum_le_sum
      intro f hf
      exact mul_le_mul_of_nonneg_left
        (edge_representative_shift c a (fun k => mean (μ k)) r ha e f)
        (mul_nonneg (hp e) (hp f))
    _ = 2*∑ e, p e*|mean (μ e)-r e| := by
      rw [weighted_pair_sum,hpsum]
      ring

end EdgeSpread
