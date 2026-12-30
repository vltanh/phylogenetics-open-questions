module

public import Bicomb.Stats

@[expose] public noncomputable section

namespace Bicomb

/-- Relations obtained by deleting a uniformly chosen tip of a bicomb.
The side statistic counts both children when they have equal sizes. -/
structure Profile where
  b : ℕ → ℝ
  u : ℕ → ℕ → ℝ
  bounds : ∀ n : ℕ, 0 ≤ b n ∧ b n ≤ 1
  small : ∀ n : ℕ, n < 4 → b n = 0
  outside : ∀ n i : ℕ, i < 2 ∨ n < i + 2 → u n i = 0
  symm : ∀ n i : ℕ, 2 ≤ i → i + 2 ≤ n → u n i = u n (n-i)
  lose : ∀ n : ℕ, 4 ≤ n → (n : ℝ) * (b n - b (n-1)) = 2 * u n 2
  shift : ∀ n i : ℕ, 2 ≤ i → i + 3 ≤ n →
    (n : ℝ) * u (n-1) i = ((i : ℝ)+1) * u n (i+1) + (n - (i : ℝ)) * u n i

namespace Profile

/-- Excess expected number of cherries whose deletion leaves a branching root,
relative to the product of the mean cherry count and the branching probability. -/
def residual (p : Profile) (n : ℕ) : ℝ :=
  2 * p.b n - p.u n 2 - p.u n 3 - (1 + p.b n) * p.b (n-2)

theorem five (p : Profile) : 3 * p.b 5 = 5 * p.b 4 ∧ 3 * p.u 5 2 = 5 * p.b 4 := by
  have e := p.lose 4 (by decide)
  have f := p.lose 5 (by decide)
  have g := p.shift 5 2 (by decide) (by decide)
  have h := p.symm 5 2 (by decide) (by decide)
  have i := p.small 3 (by decide)
  norm_num at e f g h
  constructor <;> linarith

theorem residual_six (p : Profile) :
    3 * p.residual 6 =
    (3 - p.b 4) * p.u 6 2 - 5 * p.b 4 ^ 2 - 3 * p.b 4 := by
  have e := p.lose 6 (by decide)
  have f := p.shift 6 2 (by decide) (by decide)
  obtain ⟨g, h⟩ := p.five
  norm_num [residual] at e f ⊢
  have a : 3 * p.b 6 = 5 * p.b 4 + p.u 6 2 := by linarith
  linear_combination (2 - p.b 4) * a + f - 2 * h

theorem residual_seven (p : Profile) :
    90 * p.residual 7 =
    28 * (3 - 5 * p.b 4) * p.u 6 2 - 175 * p.b 4 ^ 2 - 45 * p.b 4 := by
  have e := p.lose 6 (by decide)
  have f := p.shift 6 2 (by decide) (by decide)
  have i := p.lose 7 (by decide)
  have j := p.shift 7 2 (by decide) (by decide)
  have k := p.shift 7 3 (by decide) (by decide)
  have m := p.symm 7 3 (by decide) (by decide)
  obtain ⟨g, h⟩ := p.five
  norm_num at e f i j k m
  have a : 30 * p.b 7 = 7 * (4 * p.u 6 2 + 5 * p.b 4) := by linarith
  have b : p.b 7 = p.u 7 2 + p.u 7 3 := by linarith
  norm_num [residual]
  linear_combination (3 - 5 * p.b 4) * a + 90 * b - 30 * (1 + p.b 7) * g

theorem certificate (p : Profile) :
    p.b 4 * (5 * p.b 4 - 1) * (35 * p.b 4 + 39) =
      28 * (3 - 5 * p.b 4) * p.residual 6 - 30 * (3 - p.b 4) * p.residual 7 := by
  linear_combination -(28 / 3 * (3 - 5 * p.b 4)) * p.residual_six +
    (1 / 3 * (3 - p.b 4)) * p.residual_seven

theorem dichotomy (p : Profile) (h₆ : p.residual 6 = 0) (h₇ : p.residual 7 = 0) :
    p.b 4 = 0 ∨ p.b 4 = 1/5 := by
  have h := p.certificate
  rw [h₆, h₇, mul_zero, mul_zero, sub_zero] at h
  have hp : 0 < 35 * p.b 4 + 39 := by linarith [(p.bounds 4).1]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne') with h | h
  · exact Or.inl h
  · right; linarith

/-- Stability with respect to the unnormalised cherry-count residuals. -/
theorem stability (p : Profile) (ε : ℝ) (h₆ : |p.residual 6| ≤ ε)
    (h₇ : |p.residual 7| ≤ ε) :
    min (p.b 4) |p.b 4 - 1/5| ≤ 9 * ε := by
  obtain ⟨hl, hu⟩ := p.bounds 4
  have hε : 0 ≤ ε := (abs_nonneg _).trans h₆
  have h : p.b 4 * |5 * p.b 4 - 1| * (35 * p.b 4 + 39) ≤ 174 * ε := by
    have h' := abs_sub_le (28 * (3 - 5 * p.b 4) * p.residual 6) 0
      (30 * (3 - p.b 4) * p.residual 7)
    rw [← p.certificate, sub_zero, zero_sub, abs_neg] at h'
    simp only [abs_mul, abs_of_nonneg hl, abs_of_nonneg (show 0 ≤ 35 * p.b 4 + 39 by linarith),
      abs_of_nonneg (show 0 ≤ 3 - p.b 4 by linarith)] at h'
    norm_num at h'
    have ha : |3 - 5 * p.b 4| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb := mul_le_mul ha h₆ (abs_nonneg _) (by norm_num)
    have hc := mul_le_mul (show 3 - p.b 4 ≤ 3 by linarith) h₇ (abs_nonneg _) (by norm_num)
    linarith
  have h' : 195 * p.b 4 * |p.b 4 - 1/5| ≤ 174 * ε := by
    rw [show 5 * p.b 4 - 1 = 5 * (p.b 4 - 1/5) by ring, abs_mul] at h
    norm_num at h
    nlinarith [mul_nonneg (sq_nonneg (p.b 4)) (abs_nonneg (p.b 4 - 1/5))]
  rcases le_total (1/10 : ℝ) (p.b 4) with a | a
  · apply min_le_of_right_le
    nlinarith [abs_nonneg (p.b 4 - 1/5)]
  · apply min_le_of_left_le
    have b : (1:ℝ)/10 ≤ |p.b 4 - 1/5| := by linarith [neg_le_abs (p.b 4 - 1/5)]
    nlinarith

theorem recursion (p : Profile) (n : ℕ) (hn : 6 ≤ n) :
    (12 - 6 * p.b (n-2) + (n : ℝ) * (n - 5 : ℝ)) * p.b n =
      6 * p.residual n + 6 * p.b (n-2) +
        (n : ℝ) * (n - 5 : ℝ) * p.b (n-1) + 2 * n * p.u (n-1) 2 := by
  have a := p.lose n (by omega)
  have b := p.shift n 2 (by decide) (by omega)
  norm_num [residual] at b ⊢
  linear_combination ((n : ℝ) - 5) * a - 2 * b

theorem determined (p q : Profile) (N : ℕ) (h₄ : p.b 4 = q.b 4)
    (test : ∀ n, 6 ≤ n → n ≤ N → p.residual n = q.residual n) :
    ∀ n, n ≤ N → p.b n = q.b n ∧ ∀ i, p.u n i = q.u n i := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have e : p.b n = q.b n := by
      by_cases h : n < 4
      · rw [p.small n h, q.small n h]
      by_cases h' : n = 4
      · subst n; exact h₄
      by_cases h'' : n = 5
      · subst n; linarith [p.five.1, q.five.1]
      have h₆ : 6 ≤ n := by omega
      have hrec := p.recursion n h₆
      obtain ⟨hb, hu⟩ := ih (n-1) (by omega) (by omega)
      rw [test n h₆ hn, (ih (n-2) (by omega) (by omega)).1, hb, hu] at hrec
      have hn' : (6 : ℝ) ≤ n := by exact_mod_cast h₆
      have hpos : 0 < 12 - 6 * q.b (n-2) + (n : ℝ) * (n - 5 : ℝ) := by
        nlinarith [(q.bounds (n-2)).2]
      exact mul_left_cancel₀ hpos.ne' (hrec.trans (q.recursion n h₆).symm)
    refine ⟨e, ?_⟩
    intro i
    induction i with
    | zero => rw [p.outside n 0 (by omega), q.outside n 0 (by omega)]
    | succ i hi =>
      by_cases h : i+1 < 2 ∨ n < i+1+2
      · rw [p.outside _ _ h, q.outside _ _ h]
      obtain ⟨hb, hu⟩ := ih (n-1) (by omega) (by omega)
      by_cases h₂ : i+1 = 2
      · rw [h₂]
        have a := p.lose n (by omega)
        rw [e, hb] at a
        linarith [q.lose n (by omega)]
      have a := p.shift n i (by omega) (by omega)
      rw [hu, hi] at a
      exact mul_left_cancel₀ (show (i : ℝ) + 1 ≠ 0 by positivity)
        (add_right_cancel (a.symm.trans (q.shift n i (by omega) (by omega))))

end Profile

end Bicomb
