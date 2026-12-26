import GTRGaps.Likelihood

open scoped BigOperators

namespace GTRGaps

noncomputable def productWeight {I A : Type*} [Fintype I]
    (p : A → ℝ) (x : I → A) : ℝ := ∏ i, p (x i)

theorem product_expectation {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] (p : A → ℝ) (h : I → A → ℝ) :
    mean (productWeight p) (fun x : I → A ↦ ∏ i, h i (x i)) =
      ∏ i, ∑ a, p a * h i a := by
  unfold mean productWeight
  simp_rw [← Finset.prod_mul_distrib]
  simpa using (Finset.prod_univ_sum (fun _ : I ↦ (Finset.univ : Finset A))
    (fun i a ↦ p a * h i a)).symm

theorem product_mass {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] {p : A → ℝ} (hp : IsProbability p) :
    IsProbability (productWeight (I := I) p) := by
  refine ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ hp.1 (x i), ?_⟩
  have h := product_expectation p (fun (_ : I) (_ : A) ↦ (1 : ℝ))
  simpa [mean, hp.2] using h

theorem product_coordinate_mean {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] {p : A → ℝ} (hp : IsProbability p) (i : I) (g : A → ℝ) :
    mean (productWeight p) (fun x : I → A ↦ g (x i)) = ∑ a, p a * g a := by
  have h := product_expectation p (fun j a ↦ if j = i then g a else 1)
  have hpull (x : I → A) : (∏ j, if j = i then g (x j) else 1) = g (x i) := by simp
  simp_rw [hpull] at h
  convert h using 1
  simp only [mul_ite, mul_one]
  simp_rw [Finset.sum_ite_irrel, hp.2]
  simp

theorem product_two_coordinates {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] {p : A → ℝ} (hp : IsProbability p)
    (i j : I) (hij : i ≠ j) (g h : A → ℝ) :
    mean (productWeight p) (fun x : I → A ↦ g (x i) * h (x j)) =
      (∑ a, p a * g a) * ∑ a, p a * h a := by
  let u : I → A → ℝ := fun k a ↦
    (if k = i then g a else 1) * (if k = j then h a else 1)
  have he := product_expectation p u
  have hx (x : I → A) : (∏ k, u k (x k)) = g (x i) * h (x j) := by
    unfold u
    rw [Finset.prod_mul_distrib]
    simp
  have hu (k : I) : (∑ a, p a * u k a) =
      (if k = i then ∑ a, p a * g a else 1) *
      (if k = j then ∑ a, p a * h a else 1) := by
    by_cases hi : k = i
    · subst k
      simp [u, hij]
    · by_cases hj : k = j
      · subst k
        simp [u, hi]
      · simp [u, hi, hj, hp.2]
  simp_rw [hx, hu] at he
  rw [Finset.prod_mul_distrib] at he
  simpa using he

theorem mean_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℝ) (X : I → Ω → ℝ) :
    mean w (fun ω ↦ ∑ i, X i ω) = ∑ i, mean w (X i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_const_mul {Ω : Type*} [Fintype Ω]
    (w X : Ω → ℝ) (c : ℝ) : mean w (fun ω ↦ c * X ω) = c * mean w X := by
  simp only [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

theorem centered_indicator_moments {A : Type*} [Fintype A] [DecidableEq A]
    {p : A → ℝ} (hp : IsProbability p) (a : A) :
    (∑ b, p b * ((if b = a then (1 : ℝ) else 0) - p a)) = 0 ∧
    (∑ b, p b * ((if b = a then (1 : ℝ) else 0) - p a) ^ 2) = p a * (1 - p a) := by
  constructor
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
    simp
  · calc
      _ = (∑ b, p b * (if b = a then (1 : ℝ) else 0)) -
          2 * p a * (∑ b, p b * (if b = a then (1 : ℝ) else 0)) +
          (∑ b, p b) * p a ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b hb
        split_ifs <;> ring
      _ = _ := by simp [hp.2]; ring

theorem histogram_variance {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A]
    {p : A → ℝ} (hp : IsProbability p) (hn : 0 < Fintype.card I) (a : A) :
    mean (productWeight p) (fun x : I → A ↦ (histogram x a - p a) ^ 2) =
      p a * (1 - p a) / Fintype.card I := by
  let z : A → ℝ := fun b ↦ (if b = a then 1 else 0) - p a
  have hm := centered_indicator_moments hp a
  have hdiag (i : I) : mean (productWeight p) (fun x : I → A ↦ z (x i) ^ 2) =
      p a * (1 - p a) := by rw [product_coordinate_mean hp i (fun y => (z y)^2)]; exact hm.2
  have hcross (i j : I) (hij : i ≠ j) :
      mean (productWeight p) (fun x : I → A ↦ z (x i) * z (x j)) = 0 := by
    rw [product_two_coordinates hp i j hij, hm.1, zero_mul]
  have hs : mean (productWeight p) (fun x : I → A ↦ (∑ i, z (x i)) ^ 2) =
      (Fintype.card I : ℝ) * (p a * (1 - p a)) := by
    have hexpand (x : I → A) : (∑ i, z (x i)) ^ 2 =
        ∑ i, ∑ j, z (x i) * z (x j) := by
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hexpand, mean_sum]
    have he (i : I) : (∑ j, mean (productWeight p)
        (fun x : I → A ↦ z (x i) * z (x j))) = p a * (1 - p a) := by
      rw [Finset.sum_eq_single i]
      · simpa only [← pow_two] using hdiag i
      · intro j hj hji
        exact hcross i j (Ne.symm hji)
      · simp
    simp_rw [he]
    simp
  have hnR : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he (x : I → A) : (histogram x a - p a) ^ 2 =
      ((Fintype.card I : ℝ) ^ 2)⁻¹ * (∑ i, z (x i)) ^ 2 := by
    simp only [histogram, z, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hnR] <;> ring
  simp_rw [he]
  rw [mean_const_mul, hs]
  field_simp [hnR] <;> ring

theorem histogram_probability {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq A] (sample : I → A) (hn : 0 < Fintype.card I) :
    IsProbability (histogram sample) := by
  have hnR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn
  refine ⟨fun a ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity) hnR.le, ?_⟩
  unfold histogram
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [ne_of_gt hnR]

theorem histogram_score {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq A] (sample : I → A) (hn : 0 < Fintype.card I) (p : A → ℝ) :
    (Fintype.card I : ℝ) * (∑ a, histogram sample a * Real.log (p a)) =
      ∑ i, Real.log (p (sample i)) := by
  have hnR : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp only [Finset.mul_sum, histogram]
  have he (a : A) : (Fintype.card I : ℝ) *
      ((∑ i, if sample i = a then (1 : ℝ) else 0) / Fintype.card I * Real.log (p a)) =
      (∑ i, if sample i = a then (1 : ℝ) else 0) * Real.log (p a) := by
    field_simp [hnR] <;> ring
  simp_rw [he]
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem divergence_le_chisquare {A : Type*} [Fintype A]
    {r p : A → ℝ} (hr : IsProbability r) (hp : IsPositiveProbability p) :
    divergence r p ≤ ∑ a, (r a - p a) ^ 2 / p a := by
  have hs (a : A) : r a * (Real.log (r a) - Real.log (p a)) ≤
      (r a - p a) ^ 2 / p a + r a - p a := by
    rcases eq_or_lt_of_le (hr.1 a) with hz | hz
    · simp [← hz, pow_two, ne_of_gt (hp.1 a)]
    · have hl := Real.log_le_sub_one_of_pos (div_pos hz (hp.1 a))
      rw [Real.log_div (ne_of_gt hz) (ne_of_gt (hp.1 a))] at hl
      have hm := mul_le_mul_of_nonneg_left hl (hr.1 a)
      have he : r a * (r a / p a - 1) =
          (r a - p a) ^ 2 / p a + r a - p a := by
        field_simp [ne_of_gt (hp.1 a)] <;> ring
      rwa [he] at hm
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ hs a)
  simpa only [divergence, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hr.2, hp.2, add_sub_cancel_right] using h

theorem expected_saturated_regret {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A]
    {p : A → ℝ} (hp : IsPositiveProbability p) (hn : 0 < Fintype.card I) :
    mean (productWeight p) (fun sample : I → A ↦
      (Fintype.card I : ℝ) * divergence (histogram sample) p) ≤
      (Fintype.card A : ℝ) - 1 := by
  have hp' : IsProbability p := ⟨fun a ↦ (hp.1 a).le, hp.2⟩
  have hw := product_mass (I := I) hp'
  have hnR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn
  have hm : mean (productWeight p) (fun sample : I → A ↦
      (Fintype.card I : ℝ) * divergence (histogram sample) p) ≤
      mean (productWeight p) (fun sample : I → A ↦
      (Fintype.card I : ℝ) * ∑ a, (histogram sample a - p a) ^ 2 / p a) := by
    exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (divergence_le_chisquare (histogram_probability x hn) hp)
        hnR.le) (hw.1 x)
  apply hm.trans_eq
  rw [mean_const_mul, mean_sum]
  have he (a : A) : mean (productWeight p) (fun x : I → A ↦
      (histogram x a - p a) ^ 2 / p a) = (1 - p a) / Fintype.card I := by
    simp_rw [div_eq_mul_inv, mul_comm _ (p a)⁻¹]
    rw [mean_const_mul, histogram_variance hp' hn a]
    field_simp [ne_of_gt (hp.1 a), ne_of_gt hnR] <;> ring
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp [hp.2, ne_of_gt hnR]
  field_simp [hnR.ne']

end GTRGaps
