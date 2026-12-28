import KernelCalibration.Defs

namespace KernelCalibration
open scoped BigOperators

@[simp] theorem mass_pos (n : ℕ) : 0 < mass n := by
  unfold mass
  positivity

@[simp] theorem mass_ne_zero (n : ℕ) : mass n ≠ 0 := ne_of_gt (mass_pos n)

@[simp] theorem base_zero (b : Base) : baseSign 0 b = 1 := by simp [baseSign]

theorem base_symmetric (a b : Base) : baseSign a b = baseSign b a := by
  fin_cases a <;> fin_cases b <;> norm_num [baseSign]

theorem base_orthogonal (a b : Base) :
    (∑ x : Base, baseSign a x * baseSign b x) = if a = b then 4 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [baseSign, Fin.sum_univ_succ, Polynomial.C_ofNat]

theorem base_noise (ρ : ℝ) (a x : Base) :
    (∑ y : Base, transition ρ x y * baseSign a y) =
      (if a = 0 then 1 else ρ) * baseSign a x := by
  fin_cases a <;> fin_cases x <;>
    norm_num [transition, baseSign, Fin.sum_univ_succ] <;> ring

theorem transition_nonnegative {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (a b : Base) :
    0 ≤ transition ρ a b := by
  unfold transition
  split_ifs
  · positivity
  · exact div_nonneg (sub_nonneg.mpr h1) (by norm_num)

theorem transition_sum (ρ : ℝ) (a : Base) : (∑ b : Base, transition ρ a b) = 1 := by
  fin_cases a <;> norm_num [transition, Fin.sum_univ_succ] <;> ring

theorem transition_symmetric (ρ : ℝ) (a b : Base) :
    transition ρ a b = transition ρ b a := by simp [transition, eq_comm]

theorem tensor_sum {n : ℕ} (f : Fin n → Base → ℝ) :
    (∑ x : Word n, ∏ i, f i (x i)) = ∏ i, ∑ b : Base, f i b := by
  exact (Fintype.prod_sum f).symm

@[simp] theorem character_zero {n : ℕ} (x : Word n) : character (zeroWord n) x = 1 := by
  simp [character, zeroWord]

theorem character_symmetric {n : ℕ} (a x : Word n) : character a x = character x a := by
  simp only [character, base_symmetric]

theorem character_orthogonal {n : ℕ} (a b : Word n) :
    (∑ x : Word n, character a x * character b x) = if a = b then mass n else 0 := by
  simp only [character, ← Finset.prod_mul_distrib]
  rw [tensor_sum (fun i t => baseSign (a i) t * baseSign (b i) t)]
  simp only [base_orthogonal]
  by_cases hab : a = b
  · subst b
    simp [mass]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra h
      push_neg at h
      exact hab (funext h)
    rw [if_neg hab]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem character_dual {n : ℕ} (x y : Word n) :
    (∑ a : Word n, character a x * character a y) = if x = y then mass n else 0 := by
  simpa only [character_symmetric] using character_orthogonal x y

theorem average_add {n : ℕ} (f g : Word n → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]

theorem average_mul {n : ℕ} (c : ℝ) (f : Word n → ℝ) :
    average (fun x => c * f x) = c * average f := by
  simp [average, ← Finset.mul_sum, mul_div_assoc]

theorem average_sum {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → Word n → ℝ) :
    average (fun x => ∑ i, f i x) = ∑ i, average (f i) := by
  simp only [average, Finset.sum_div]
  exact Finset.sum_comm

@[simp] theorem coefficient_character {n : ℕ} (a b : Word n) :
    coefficient (character a) b = if a = b then 1 else 0 := by
  simp only [coefficient, average, character_orthogonal]
  split_ifs <;> simp

theorem fourier_inversion {n : ℕ} (f : Word n → ℝ) (x : Word n) :
    (∑ a : Word n, coefficient f a * character a x) = f x := by
  unfold coefficient average
  calc
    (∑ a : Word n, ((∑ y : Word n, f y * character a y) / mass n) * character a x)
        = (∑ y : Word n, f y * ∑ a : Word n, character a y * character a x) / mass n := by
          simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = f x := by simp [character_dual, eq_comm]

theorem coefficient_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Word n → ℝ) (a : Word n) :
    coefficient (fun x => ∑ i, f i x) a = ∑ i, coefficient (f i) a := by
  simp only [coefficient, Finset.sum_mul]
  exact average_sum _

theorem coefficient_mul {n : ℕ} (c : ℝ) (f : Word n → ℝ) (a : Word n) :
    coefficient (fun x => c * f x) a = c * coefficient f a := by
  simp only [coefficient, mul_assoc, average_mul]

theorem parseval {n : ℕ} (f g : Word n → ℝ) :
    average (fun x => f x * g x) = ∑ a : Word n, coefficient f a * coefficient g a := by
  calc
    average (fun x => f x * g x) =
        average (fun x => ∑ a : Word n, coefficient g a * (f x * character a x)) := by
          congr 1
          funext x
          rw [← fourier_inversion g x, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = _ := by
      rw [average_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [average_mul, mul_comm]
      rfl

theorem degree_le {n : ℕ} (a : Word n) : degree a ≤ n := by
  simpa [degree] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => a i ≠ 0)

theorem degree_zero_iff {n : ℕ} (a : Word n) : degree a = 0 ↔ a = zeroWord n := by
  classical
  simp [degree, Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff, zeroWord]

theorem noise_character {n : ℕ} (ρ : ℝ) (a x : Word n) :
    noise ρ (character a) x = ρ ^ degree a * character a x := by
  simp only [noise, wordTransition, character, ← Finset.prod_mul_distrib]
  rw [tensor_sum (fun i t => transition ρ (x i) t * baseSign (a i) t)]
  simp only [base_noise, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite]
  simp [degree]

theorem word_transition_sum {n : ℕ} (ρ : ℝ) (x : Word n) :
    (∑ y : Word n, wordTransition ρ x y) = 1 := by
  simp only [wordTransition]
  rw [tensor_sum]
  simp [transition_sum]

theorem word_transition_symmetric {n : ℕ} (ρ : ℝ) (x y : Word n) :
    wordTransition ρ x y = wordTransition ρ y x := by
  simp only [wordTransition, transition_symmetric]

theorem average_noise {n : ℕ} (ρ : ℝ) (f : Word n → ℝ) :
    average (noise ρ f) = average f := by
  unfold average noise
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [word_transition_symmetric ρ _ y]
  rw [← Finset.sum_mul, word_transition_sum]
  ring

theorem noise_expansion {n : ℕ} (ρ : ℝ) (f : Word n → ℝ) (x : Word n) :
    noise ρ f x = ∑ a : Word n, coefficient f a * ρ ^ degree a * character a x := by
  calc
    noise ρ f x = ∑ y : Word n, wordTransition ρ x y *
        (∑ a : Word n, coefficient f a * character a y) := by
          simp only [fourier_inversion, noise]
    _ = ∑ a : Word n, coefficient f a * noise ρ (character a) x := by
          simp only [noise, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ = _ := by simp only [noise_character, mul_assoc]

theorem noise_correlation {n : ℕ} (ρ : ℝ) (f : Word n → ℝ) :
    average (fun x => f x * noise ρ f x) =
      ∑ a : Word n, ρ ^ degree a * (coefficient f a) ^ 2 := by
  simp_rw [noise_expansion, Finset.mul_sum]
  rw [average_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    average (fun x => f x * (coefficient f a * ρ ^ degree a * character a x)) =
        (coefficient f a * ρ ^ degree a) * coefficient f a := by
          unfold coefficient
          rw [← average_mul]
          congr 1
          funext x
          ring
    _ = _ := by ring

theorem scalar_moment_formula {n : ℕ} (ρ : ℝ) (f : Word n → ℝ) :
    scalarMoment ρ f =
      2 * ∑ a : Word n, (coefficient f a)^2 * (1 - ρ ^ degree a) := by
  have expand : scalarMoment ρ f =
      average (fun x => f x ^ 2) - 2 * average (fun x => f x * noise ρ f x) +
        average (noise ρ (fun x => f x ^ 2)) := by
    have point (x : Word n) : (∑ y, wordTransition ρ x y * (f x - f y)^2) =
        f x ^ 2 - 2 * (f x * noise ρ f x) + noise ρ (fun y => f y ^ 2) x := by
      calc
        _ = ∑ y, (f x ^ 2 * wordTransition ρ x y -
              2 * (f x * (wordTransition ρ x y * f y)) + wordTransition ρ x y * f y ^ 2) := by
            apply Finset.sum_congr rfl
            intro y _
            ring
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              word_transition_sum, mul_one, ← Finset.mul_sum, ← Finset.mul_sum]
            rfl
    simp only [scalarMoment, average, point, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [expand, average_noise, noise_correlation]
  have hp : average (fun x => f x ^ 2) = ∑ a : Word n, (coefficient f a)^2 := by
    simpa only [pow_two] using parseval f f
  rw [hp]
  have he (a : Word n) : coefficient f a ^ 2 * (1 - ρ ^ degree a) =
      coefficient f a ^ 2 - ρ ^ degree a * coefficient f a ^ 2 := by ring
  simp only [he, Finset.sum_sub_distrib]
  ring

theorem energy_nonnegative {n d : ℕ} (f : Word n → Fin d → ℝ) (a : Word n) :
    0 ≤ energy f a := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem expected_distance_formula {n d : ℕ} (ρ : ℝ) (f : Word n → Fin d → ℝ) :
    expectedDistance ρ f =
      2 * ∑ a : Word n, energy f a * (1 - ρ ^ degree a) := by
  have hs : expectedDistance ρ f = ∑ z : Fin d, scalarMoment ρ (fun x => f x z) := by
    unfold expectedDistance scalarMoment
    simp_rw [Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Word n)))]
    rw [average_sum]
  rw [hs]
  simp_rw [scalar_moment_formula]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [energy, Finset.sum_mul]

end KernelCalibration
