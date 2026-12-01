import SparseSPIn.SelectorDefs

noncomputable section
open scoped BigOperators Classical

namespace SparseSPIn
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem iid_weight_nonnegative (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (N : ℕ) (x : Sample α N) : 0 ≤ iidWeight p N x := by
  exact Finset.prod_nonneg (fun t _ => hp (x t))

theorem iid_weight_total (p : α → ℝ) (hp : ∑ a, p a = 1) (N : ℕ) :
    (∑ x : Sample α N, iidWeight p N x) = 1 := by
  unfold iidWeight
  rw [← Fintype.prod_sum]
  simp [hp]

theorem tensor_mean (p : α → ℝ) (N : ℕ) (f : Fin N → α → ℝ) :
    iidMean p N (fun x => ∏ t, f t (x t)) = ∏ t, ∑ a, p a * f t a := by
  unfold iidMean iidWeight
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t a => p a * f t a)).symm

theorem mean_constant (p : α → ℝ) (hp : ∑ a, p a = 1) (N : ℕ) (c : ℝ) :
    iidMean p N (fun _ => c) = c := by
  unfold iidMean
  rw [← Finset.sum_mul, iid_weight_total p hp, one_mul]

theorem mean_add (p : α → ℝ) (N : ℕ) (f g : Sample α N → ℝ) :
    iidMean p N (fun x => f x + g x) = iidMean p N f + iidMean p N g := by
  simp [iidMean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (p : α → ℝ) (N : ℕ) (f g : Sample α N → ℝ) :
    iidMean p N (fun x => f x - g x) = iidMean p N f - iidMean p N g := by
  simp [iidMean, mul_sub, Finset.sum_sub_distrib]

theorem mean_scale (p : α → ℝ) (N : ℕ) (c : ℝ) (f : Sample α N → ℝ) :
    iidMean p N (fun x => c * f x) = c * iidMean p N f := by
  simp only [iidMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem mean_div (p : α → ℝ) (N : ℕ) (f : Sample α N → ℝ) (c : ℝ) :
    iidMean p N (fun x => f x / c) = iidMean p N f / c := by
  simp only [iidMean, mul_div_assoc, Finset.sum_div]

theorem mean_sum {β : Type*} [Fintype β] (p : α → ℝ) (N : ℕ)
    (f : β → Sample α N → ℝ) :
    iidMean p N (fun x => ∑ b, f b x) = ∑ b, iidMean p N (f b) := by
  simp only [iidMean, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_coordinate (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (i : Fin N) (f : α → ℝ) :
    iidMean p N (fun x => f (x i)) = ∑ a, p a * f a := by
  let F : Fin N → α → ℝ := fun t a => if t = i then f a else 1
  have hx (x : Sample α N) : (∏ t, F t (x t)) = f (x i) := by simp [F]
  have hs (t : Fin N) : (∑ a, p a * F t a) =
      if t = i then (∑ a, p a * f a) else 1 := by
    by_cases ht : t = i <;> simp [F, ht, hp]
  have h := tensor_mean p N F
  simp_rw [hx, hs] at h
  simpa using h

theorem mean_two_coordinates (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (i j : Fin N) (hij : i ≠ j) (f g : α → ℝ) :
    iidMean p N (fun x => f (x i) * g (x j)) =
      (∑ a, p a * f a) * (∑ a, p a * g a) := by
  let F : Fin N → α → ℝ := fun t a =>
    (if t = i then f a else 1) * (if t = j then g a else 1)
  have hx (x : Sample α N) : (∏ t, F t (x t)) = f (x i) * g (x j) := by
    simp only [F, Finset.prod_mul_distrib]
    simp
  have hs (t : Fin N) : (∑ a, p a * F t a) =
      (if t = i then (∑ a, p a * f a) else 1) *
      (if t = j then (∑ a, p a * g a) else 1) := by
    by_cases hi : t = i
    · subst t; simp [F, hij]
    · by_cases hj : t = j
      · subst t; simp [F, hi]
      · simp [F, hi, hj, hp]
  have h := tensor_mean p N F
  simp_rw [hx, hs] at h
  simp only [Finset.prod_mul_distrib] at h
  simpa using h

theorem count_mean (p : α → ℝ) (hp : ∑ a, p a = 1) (N : ℕ) (a : α) :
    iidMean p N (fun x => rawCount x a) = N * p a := by
  unfold rawCount
  rw [mean_sum]
  have ht (t : Fin N) : iidMean p N (fun x => if x t = a then 1 else 0) = p a := by
    rw [mean_coordinate p hp N t (fun z : α => if z = a then 1 else 0)]
    simp [mul_ite]
  simp [ht]

theorem count_square_mean (p : α → ℝ) (hp : ∑ a, p a = 1) (N : ℕ) (a : α) :
    iidMean p N (fun x => (rawCount x a) ^ 2) =
      (N : ℝ) * p a + (N : ℝ) * ((N : ℝ) - 1) * (p a) ^ 2 := by
  have hx (x : Sample α N) : (rawCount x a) ^ 2 =
      ∑ i, ∑ j, (if x i = a then (1 : ℝ) else 0) *
        (if x j = a then (1 : ℝ) else 0) := by
    simp only [rawCount, pow_two, Finset.sum_mul_sum]
  have hc (i j : Fin N) : iidMean p N (fun x =>
      (if x i = a then (1 : ℝ) else 0) * (if x j = a then (1 : ℝ) else 0)) =
      (p a) ^ 2 + (if i = j then p a - (p a) ^ 2 else 0) := by
    by_cases hij : i = j
    · subst j
      have hb (x : Sample α N) :
          (if x i = a then (1 : ℝ) else 0) * (if x i = a then (1 : ℝ) else 0) =
            if x i = a then 1 else 0 := by split_ifs <;> ring
      simp_rw [hb]
      rw [mean_coordinate p hp N i (fun z : α => if z = a then 1 else 0)]
      simp [mul_ite]
    · rw [mean_two_coordinates p hp N i j hij
        (fun z : α => if z = a then 1 else 0) (fun z : α => if z = a then 1 else 0)]
      simp [mul_ite, hij, pow_two]
  simp_rw [hx, mean_sum, hc]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem coordinate_square_error (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (hN : 0 < N) (a : α) :
    iidMean p N (fun x => (frequency x a - p a) ^ 2) =
      (p a - (p a) ^ 2) / N := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have he (x : Sample α N) : (frequency x a - p a) ^ 2 =
      (rawCount x a) ^ 2 / (N : ℝ) ^ 2 -
        (2 * p a) * (rawCount x a / N) + (p a) ^ 2 := by
    unfold frequency
    ring
  simp_rw [he]
  rw [mean_add, mean_sub, mean_div, mean_scale, mean_div,
    mean_constant p hp, count_mean p hp, count_square_mean p hp]
  field_simp [hn]
  ring

theorem exact_empirical_second_moment (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (hN : 0 < N) :
    iidMean p N (empiricalLoss p) = (1 - ∑ a, (p a) ^ 2) / N := by
  unfold empiricalLoss
  rw [mean_sum]
  simp_rw [coordinate_square_error p hp N hN]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hp]

theorem empirical_second_moment_bound (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (hN : 0 < N) :
    iidMean p N (empiricalLoss p) ≤ 1 / N := by
  rw [exact_empirical_second_moment p hp N hN]
  have hs : 0 ≤ ∑ a, (p a) ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  apply div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem pair_error_control (p : α → ℝ) {N : ℕ} (x : Sample α N) (a b : α) :
    ((frequency x a - frequency x b) - (p a - p b)) ^ 2 ≤
      2 * empiricalLoss p x := by
  let e : α → ℝ := fun z => frequency x z - p z
  by_cases hab : a = b
  · subst b
    have hs : 0 ≤ empiricalLoss p x := Finset.sum_nonneg (fun z _ => sq_nonneg _)
    simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs
  · have hsum : (e a) ^ 2 + (e b) ^ 2 ≤ ∑ z, (e z) ^ 2 := by
      calc
        (e a) ^ 2 + (e b) ^ 2 = ∑ z ∈ ({a, b} : Finset α), (e z) ^ 2 := by simp [hab]
        _ ≤ ∑ z, (e z) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hdiff := sq_nonneg (e a + e b)
    have he : (frequency x a - frequency x b) - (p a - p b) = e a - e b := by
      dsimp [e]
      ring
    rw [he]
    change (e a - e b) ^ 2 ≤ 2 * ∑ z, (e z) ^ 2
    nlinarith

theorem block_risk_nonnegative (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (N : ℕ) (ε : ℝ) : 0 ≤ blockRisk p N ε := by
  classical
  unfold blockRisk iidMean
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (iid_weight_nonnegative p hp0 N x) (by dsimp only; split_ifs <;> norm_num)

theorem calibrated_block_failure (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2) :
    blockRisk p N ε ≤ 1 / 16 := by
  classical
  have hpoint (x : Sample α N) :
      ε ^ 2 * (if PairBad p ε x then (1 : ℝ) else 0) ≤ 2 * empiricalLoss p x := by
    split_ifs with hbad
    · obtain ⟨a, b, hab⟩ := hbad
      have hc := pair_error_control p x a b
      have hs : ε ^ 2 < ((frequency x a - frequency x b) - (p a - p b)) ^ 2 := by
        simpa only [sq_abs] using (sq_lt_sq₀ (le_of_lt hε)
          (abs_nonneg ((frequency x a - frequency x b) - (p a - p b)))).mpr hab
      simpa using le_trans (le_of_lt hs) hc
    · have hl : 0 ≤ empiricalLoss p x := Finset.sum_nonneg (fun a _ => sq_nonneg _)
      simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl
  have he : ε ^ 2 * blockRisk p N ε ≤ 2 * iidMean p N (empiricalLoss p) := by
    unfold blockRisk iidMean
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have h := mul_le_mul_of_nonneg_left (hpoint x) (iid_weight_nonnegative p hp0 N x)
    nlinarith
  have hl := empirical_second_moment_bound p hp N hN
  have hr := block_risk_nonnegative p hp0 N ε
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hmul : (N : ℝ) * (ε ^ 2 * blockRisk p N ε) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (le_trans he (mul_le_mul_of_nonneg_left hl (by norm_num))) (le_of_lt hn)
    have hid : (N : ℝ) * (2 * (1 / (N : ℝ))) = 2 := by field_simp [ne_of_gt hn]
    rw [hid] at h
    exact h
  nlinarith [mul_le_mul_of_nonneg_right hcal hr]

end SparseSPIn
