import ShrinkingEdge.Likelihood

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

theorem expect_congr {α : Type*} [Fintype α] (p : α → ℝ) (n : ℕ)
    (f g : Sample α n → ℝ) (h : ∀ w, f w = g w) :
    expect p n f = expect p n g := by
  congr 1
  exact funext h

theorem expect_const {α : Type*} [Fintype α] (p : α → ℝ) (hp : IsLaw p)
    (n : ℕ) (z : ℝ) : expect p n (fun _ => z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [expect, ih, ← Finset.sum_mul, hp.2, one_mul]

theorem expect_add {α : Type*} [Fintype α] (p : α → ℝ) (n : ℕ)
    (f g : Sample α n → ℝ) :
    expect p n (fun w => f w + g w) = expect p n f + expect p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
      simp only [expect, ih, mul_add, Finset.sum_add_distrib]

theorem expect_mul {α : Type*} [Fintype α] (p : α → ℝ) (n : ℕ)
    (z : ℝ) (f : Sample α n → ℝ) :
    expect p n (fun w => z * f w) = z * expect p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp only [expect, ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring

theorem expect_sub {α : Type*} [Fintype α] (p : α → ℝ) (n : ℕ)
    (f g : Sample α n → ℝ) :
    expect p n (fun w => f w - g w) = expect p n f - expect p n g := by
  calc
    _ = expect p n (fun w => f w + (-1) * g w) := by
      apply expect_congr
      intro w
      ring
    _ = _ := by rw [expect_add, expect_mul]; ring

theorem expect_div {α : Type*} [Fintype α] (p : α → ℝ) (n : ℕ)
    (f : Sample α n → ℝ) (z : ℝ) :
    expect p n (fun w => f w / z) = expect p n f / z := by
  simpa only [div_eq_mul_inv, mul_comm] using expect_mul p n z⁻¹ f

theorem expect_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (n : ℕ) (f : β → Sample α n → ℝ) :
    expect p n (fun w => ∑ b, f b w) = ∑ b, expect p n (f b) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp only [expect, ih, Finset.mul_sum]
      exact Finset.sum_comm

theorem expect_mono {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (n : ℕ) (f g : Sample α n → ℝ)
    (h : ∀ w, f w ≤ g w) : expect p n f ≤ expect p n g := by
  induction n generalizing f g with
  | zero => exact h ()
  | succ n ih =>
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (ih _ _ (fun w => h (a, w))) (hp a)

theorem counts_size {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (w : Sample α n) : size (counts w) = n := by
  induction n generalizing w with
  | zero => simp [size, counts]
  | succ n ih =>
      rcases w with ⟨a, w⟩
      change (∑ b, ((if a = b then 1 else 0) + counts w b)) = n + 1
      rw [Finset.sum_add_distrib]
      have hhit : (∑ b, if a = b then (1 : ℕ) else 0) = 1 := by simp
      rw [hhit, show (∑ b, counts w b) = n from ih w]
      omega

theorem counts_succ_cast {α : Type*} [DecidableEq α] (n : ℕ)
    (u a : α) (w : Sample α n) :
    (counts (n := n + 1) (u, w) a : ℝ) =
      (if u = a then 1 else 0) + (counts w a : ℝ) := by
  simp only [counts, Nat.cast_add]
  split_ifs <;> norm_num

theorem expected_count {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (n : ℕ) (a : α) :
    expect p n (fun w => (counts w a : ℝ)) = n * p a := by
  induction n with
  | zero => simp [expect, counts]
  | succ n ih =>
      simp only [expect, counts_succ_cast, expect_add, expect_const p hp, ih,
        mul_add, Finset.sum_add_distrib]
      have hhit : (∑ u, p u * (if u = a then (1 : ℝ) else 0)) = p a := by
        simp
      rw [hhit, ← Finset.sum_mul, hp.2]
      push_cast
      ring

theorem expected_count_square {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (n : ℕ) (a : α) :
    expect p n (fun w => (counts w a : ℝ) ^ 2) =
      n * p a + (n : ℝ) * (n - 1 : ℝ) * p a ^ 2 := by
  induction n with
  | zero => simp [expect, counts]
  | succ n ih =>
      have step : ∀ u, expect p n (fun w => (counts (n := n + 1) (u, w) a : ℝ) ^ 2) =
          (if u = a then (1 : ℝ) else 0) +
          2 * (if u = a then (1 : ℝ) else 0) * (n * p a) +
          (n * p a + (n : ℝ) * (n - 1 : ℝ) * p a ^ 2) := by
        intro u
        calc
          _ = expect p n (fun w => (if u = a then (1 : ℝ) else 0) +
              (2 * (if u = a then (1 : ℝ) else 0)) * (counts w a : ℝ) +
              (counts w a : ℝ) ^ 2) := by
            apply expect_congr
            intro w
            rw [counts_succ_cast]
            split_ifs <;> ring
          _ = _ := by
            rw [expect_add, expect_add, expect_const p hp, expect_mul,
              expected_count p hp, ih]
      rw [expect]
      simp_rw [step, mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hhit : (∑ u, p u * (if u = a then (1 : ℝ) else 0)) = p a := by simp
      have hcross : (∑ u, p u * (2 * (if u = a then (1 : ℝ) else 0) * (n * p a))) =
          2 * p a * (n * p a) := by
        calc
          _ = (2 * (n * p a)) * ∑ u, p u * (if u = a then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u _
            ring
          _ = _ := by rw [hhit]; ring
      rw [hhit, hcross, ← Finset.sum_mul, hp.2]
      push_cast
      ring

theorem expected_centered_square {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (n : ℕ) (a : α) :
    expect p n (fun w => ((counts w a : ℝ) - n * p a) ^ 2) =
      n * p a * (1 - p a) := by
  calc
    _ = expect p n (fun w => (counts w a : ℝ) ^ 2 -
        (2 * n * p a) * (counts w a : ℝ) + (n * p a) ^ 2) := by
      apply expect_congr
      intro w
      ring
    _ = _ := by
      rw [expect_add, expect_sub, expect_mul, expect_const p hp,
        expected_count p hp, expected_count_square p hp]
      ring

theorem expected_pearson {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (n : ℕ) (hn : 0 < n) :
    expect p n (fun w => pearson p (empirical (counts w))) =
      ((Fintype.card α : ℝ) - 1) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have one : ∀ a, expect p n (fun w =>
      (empirical (counts w) a - p a) ^ 2 / p a) = (1 - p a) / n := by
    intro a
    calc
      _ = expect p n (fun w => ((counts w a : ℝ) - n * p a) ^ 2 /
          ((n : ℝ) ^ 2 * p a)) := by
        apply expect_congr
        intro w
        rw [empirical, counts_size]
        field_simp [hn0, ne_of_gt (hp0 a)]
        <;> ring
      _ = (n * p a * (1 - p a)) / ((n : ℝ) ^ 2 * p a) := by
        rw [expect_div, expected_centered_square p hp]
      _ = (1 - p a) / n := by field_simp [hn0, ne_of_gt (hp0 a)]
  simp only [pearson]
  rw [expect_sum]
  simp_rw [one]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hp.2]
  simp

theorem probability_bounds {α : Type*} [Fintype α]
    (p : α → ℝ) (hp : IsLaw p) (n : ℕ) (event : Sample α n → Prop) :
    0 ≤ probability p n event ∧ probability p n event ≤ 1 := by
  classical
  constructor
  · have h := expect_mono p hp.1 n (fun _ => 0)
      (fun w => if event w then 1 else 0) (by intro w; split_ifs <;> norm_num)
    simpa [probability, expect_const p hp] using h
  · have h := expect_mono p hp.1 n (fun w => if event w then 1 else 0)
      (fun _ => 1) (by intro w; split_ifs <;> norm_num)
    simpa [probability, expect_const p hp] using h

theorem probability_not {α : Type*} [Fintype α]
    (p : α → ℝ) (hp : IsLaw p) (n : ℕ) (event : Sample α n → Prop) :
    probability p n (fun w => ¬ event w) = 1 - probability p n event := by
  classical
  have heq : expect p n (fun w => (if event w then (1 : ℝ) else 0) +
      (if ¬ event w then (1 : ℝ) else 0)) = 1 := by
    calc
      _ = expect p n (fun _ => (1 : ℝ)) := by
        apply expect_congr
        intro w
        by_cases h : event w <;> simp [h]
      _ = 1 := expect_const p hp n 1
  rw [expect_add] at heq
  change probability p n event + probability p n (fun w => ¬ event w) = 1 at heq
  linarith

theorem bad_fit_risk {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a)
    (wrong : (α → ℝ) → Prop) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hwrong : ∀ q, wrong q → IsLaw q ∧ δ ≤ L * l1 p q)
    (n : ℕ) (hn : 0 < n) :
    probability p n (badFit p wrong) ≤
      16 * L ^ 2 * ((Fintype.card α : ℝ) - 1) / ((n : ℝ) * δ ^ 2) := by
  classical
  have pointwise : ∀ w : Sample α n,
      δ ^ 2 * (if badFit p wrong w then (1 : ℝ) else 0) ≤
      16 * L ^ 2 * pearson p (empirical (counts w)) := by
    intro w
    have hchi : 0 ≤ pearson p (empirical (counts w)) :=
      Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hp.1 a)
    by_cases hbad : badFit p wrong w
    · rcases hbad with ⟨q, hw, hf⟩
      have hq := hwrong q hw
      have hfit := likelihood_l1_bound (counts w) p q hp hp0 hq.1
        (by rw [counts_size]; exact hn) hf
      have hd : δ ^ 2 ≤ L ^ 2 * l1 p q ^ 2 := by
        have habs : 0 ≤ l1 p q := Finset.sum_nonneg fun a _ => abs_nonneg _
        have hs := mul_self_le_mul_self hδ.le hq.2
        nlinarith
      have hm := mul_le_mul_of_nonneg_left hfit (sq_nonneg L)
      simp only [if_pos (show badFit p wrong w from ⟨q, hw, hf⟩), mul_one]
      nlinarith
    · simp only [if_neg hbad, mul_zero]
      positivity
  have hm := expect_mono p hp.1 n _ _ pointwise
  rw [expect_mul, expect_mul, expected_pearson p hp hp0 n hn] at hm
  change δ ^ 2 * probability p n (badFit p wrong) ≤
    16 * L ^ 2 * (((Fintype.card α : ℝ) - 1) / n) at hm
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ (mul_pos hnpos (sq_pos_of_pos hδ))).2
  have heq : (16 * L ^ 2 * (((Fintype.card α : ℝ) - 1) / n)) * n =
      16 * L ^ 2 * ((Fintype.card α : ℝ) - 1) := by field_simp [ne_of_gt hnpos]
  have hh := mul_le_mul_of_nonneg_right hm hnpos.le
  rw [heq] at hh
  nlinarith

end
end ShrinkingEdge
