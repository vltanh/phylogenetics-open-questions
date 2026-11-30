import MultiplicityBalance.Multiplicity

set_option autoImplicit false

namespace MultiplicityBalance

open scoped BigOperators

theorem count_contraction {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (sample : I → A) (f : A → ℝ) :
    (∑ a, alleleCount sample a * f a) = ∑ i, f (sample i) := by
  classical
  simp only [alleleCount, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp

theorem allele_count_total {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (sample : I → A) : ∑ a, alleleCount sample a = (Fintype.card I : ℝ) := by
  simpa using count_contraction sample (fun _ => 1)

/-- Exact equality with every individual triple's score, for ANY score function. -/
theorem all_individual_score_contraction
    {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [DecidableEq A]
    (x : I → A) (y : J → A) (z : K → A) (score : A → A → A → ℝ) :
    contractedScore x y z score = literalScore x y z score := by
  unfold contractedScore tensorCount literalScore
  calc
    (∑ a, ∑ b, ∑ c, alleleCount x a * alleleCount y b * alleleCount z c * score a b c) =
        ∑ a, alleleCount x a * (∑ b, alleleCount y b * (∑ c, alleleCount z c * score a b c)) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      ring
    _ = ∑ i, ∑ b, alleleCount y b * (∑ c, alleleCount z c * score (x i) b c) :=
      count_contraction x _
    _ = ∑ i, ∑ j, ∑ c, alleleCount z c * score (x i) (y j) c := by
      apply Finset.sum_congr rfl
      intro i hi
      exact count_contraction y _
    _ = ∑ i, ∑ j, ∑ k, score (x i) (y j) (z k) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact count_contraction z _

theorem tensor_count_total
    {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [DecidableEq A]
    (x : I → A) (y : J → A) (z : K → A) :
    (∑ a, ∑ b, ∑ c, tensorCount x y z a b c) =
      (Fintype.card I : ℝ) * Fintype.card J * Fintype.card K := by
  have h := all_individual_score_contraction x y z (fun _ _ _ => 1)
  simpa [contractedScore, literalScore, nsmul_eq_mul, mul_assoc] using h

theorem weighted_locus_contraction {L A : Type*} [Fintype L] [Fintype A] [DecidableEq A]
    {I J K : L → Type*} [∀ l, Fintype (I l)] [∀ l, Fintype (J l)] [∀ l, Fintype (K l)]
    (x : ∀ l, I l → A) (y : ∀ l, J l → A) (z : ∀ l, K l → A)
    (weights : L → ℝ) (score : A → A → A → ℝ) :
    (∑ l, weights l * contractedScore (x l) (y l) (z l) score) =
      ∑ l, weights l * literalScore (x l) (y l) (z l) score := by
  simp_rw [all_individual_score_contraction]

/-- Two scalar multiplications construct each supplied-count tensor entry. -/
theorem tensor_multiplication_count {A : Type*} [Fintype A] :
    (∑ _a : A, ∑ _b : A, ∑ _c : A, (2 : ℕ)) = 2 * (Fintype.card A)^3 := by
  simp
  <;> ring

/-- The topology contrast in a clock-CFN triple likelihood. A is the pure orbit,
B the designated sister orbit, and C each of the other two orbits. -/
theorem cfn_likelihood_contrast (a b c d A B C : ℝ) :
    (a * Real.log A + b * Real.log B + (c + d) * Real.log C) -
      (a * Real.log A + c * Real.log B + (b + d) * Real.log C) =
        (b - c) * (Real.log B - Real.log C) := by ring

theorem cfn_likelihood_dominance (a b c d A B C : ℝ)
    (hbc : c ≤ b) (hC : 0 < C) (hBC : C ≤ B) :
    a * Real.log A + c * Real.log B + (b + d) * Real.log C ≤
      a * Real.log A + b * Real.log B + (c + d) * Real.log C := by
  have hm := mul_nonneg (sub_nonneg.mpr hbc)
    (sub_nonneg.mpr (Real.log_le_log hC hBC))
  rw [← cfn_likelihood_contrast a b c d A B C] at hm
  linarith

end MultiplicityBalance
