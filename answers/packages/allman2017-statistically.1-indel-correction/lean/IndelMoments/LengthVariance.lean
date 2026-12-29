module
public import IndelMoments.Channel

@[expose] public section

namespace IndelMoments

noncomputable section

open scoped BigOperators

theorem average_indicator_sum {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) :
    average (fun _ : I => p) (fun x => ∑ i, if x i then 1 else 0) =
      (Fintype.card I : ℝ) * p := by
  rw [average_sum]
  simp_rw [average_indicator]
  simp

/-- The exact second moment under the explicitly defined product Bernoulli law.
The diagonal terms use I_i^2=I_i; distinct coordinates factor independently. -/
theorem average_indicator_sum_square {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) :
    average (fun _ : I => p) (fun x => (∑ i, if x i then 1 else 0) ^ 2) =
      (Fintype.card I : ℝ) * p * (1 - p) + ((Fintype.card I : ℝ) * p) ^ 2 := by
  classical
  have hexpand (x : I → Bool) :
      (∑ i, if x i then (1 : ℝ) else 0) ^ 2 =
        ∑ i, ∑ j, (if x i then (1 : ℝ) else 0) * (if x j then 1 else 0) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hpair (i j : I) :
      average (fun _ : I => p)
        (fun x => (if x i then (1 : ℝ) else 0) * (if x j then 1 else 0)) =
      p * p + if j = i then p - p * p else 0 := by
    by_cases hij : i = j
    · subst j
      have hid (x : I → Bool) :
          (if x i then (1 : ℝ) else 0) * (if x i then 1 else 0) =
          (if x i then 1 else 0) := by
        cases x i <;> norm_num
      rw [average_congr _ hid, average_indicator]
      simp <;> ring
    · rw [average_indicator_pair _ i j hij]
      simp [Ne.symm hij]
  rw [average_congr _ hexpand]
  simp_rw [average_sum, hpair]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Second moment of the actual emitted length, including both independent
survival and insertion indicators at every ancestral position. -/
theorem exact_length_second_moment (m : ℕ) (p u : ℝ) :
    fullLengthSecondMoment m p u =
      (m : ℝ) * lengthVarianceRatio p u + ((m : ℝ) * lengthRatio p u) ^ 2 := by
  have hinner (d : Fin m → Bool) :
      average (fun _ : Fin m => u) (fun b => outputLength d b ^ 2) =
      (∑ i, if d i then (1 : ℝ) else 0) ^ 2 +
        (2 * ∑ i, if d i then (1 : ℝ) else 0) * ((m : ℝ) * u) +
        ((m : ℝ) * u * (1 - u) + ((m : ℝ) * u) ^ 2) := by
    have he (b : Fin m → Bool) :
        outputLength d b ^ 2 =
          (∑ i, if d i then (1 : ℝ) else 0) ^ 2 +
          (2 * ∑ i, if d i then (1 : ℝ) else 0) *
            (∑ i, if b i then (1 : ℝ) else 0) +
          (∑ i, if b i then (1 : ℝ) else 0) ^ 2 := by
      unfold outputLength
      ring
    rw [average_congr _ he]
    simp_rw [average_add, average_const, average_const_mul,
      average_indicator_sum, average_indicator_sum_square]
    simp
  unfold fullLengthSecondMoment historyAverage
  simp_rw [hinner, average_add, average_mul_const, average_const_mul,
    average_const, average_indicator_sum, average_indicator_sum_square]
  simp [lengthVarianceRatio, lengthRatio]
  ring

/-- Formal part of `thm:leafmoments`. -/
theorem exact_length_variance (m : ℕ) (p u : ℝ) :
    fullLengthVariance m p u = (m : ℝ) * lengthVarianceRatio p u := by
  unfold fullLengthVariance
  rw [exact_length_second_moment, exact_length_moment]
  ring

end

end IndelMoments
