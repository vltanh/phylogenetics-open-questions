module
public import ThinBinets.Counting

@[expose] public section

namespace ThinBinets

open Filter Topology

theorem momentGap_pos {ε : ℝ} (hε : 0 < ε) : 0 < momentGap ε := by
  have hd : 0 < ε + 2 := by linarith
  have hq : 0 < (1 / 3 : ℝ) + ε := by positivity
  have hlo := Real.lt_log_one_add_of_pos hε
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1 + ε / 3 by positivity)
  have hr : ε / 3 < ((1 / 3 : ℝ) + ε) * (2 * ε / (ε + 2)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hd]
    nlinarith [sq_pos_of_pos hε]
  have hm := mul_lt_mul_of_pos_left hlo hq
  have he : (3 + ε) / 3 = 1 + ε / 3 := by ring
  unfold momentGap
  rw [he]
  linarith

/-- Elementary logarithmic growth, specialized to the explicit prefix-code
bound. The conclusion is proved, rather than supplied as a small-entropy
assumption. -/
theorem prefix_entropy_eventually_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) <
        δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hlog : Tendsto
      (fun n : ℕ => Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hshift
  have hsmall : ∀ᶠ n : ℕ in atTop,
      Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2) < δ / 16 :=
    hlog.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 16))
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ)] with n hs hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hden : 0 < (n : ℝ) + 2 := by positivity
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith)
  have hl : Real.log ((n : ℝ) + 2) < δ / 16 * ((n : ℝ) + 2) :=
    (div_lt_iff₀ hden).mp hs
  calc
    (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2)
        ≤ (2 * (n : ℝ)) * Real.log ((n : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog0
    _ < (2 * (n : ℝ)) * (δ / 16 * ((n : ℝ) + 2)) :=
      mul_lt_mul_of_pos_left hl (by positivity)
    _ ≤ (2 * (n : ℝ)) * (δ / 16 * (2 * (n : ℝ))) := by
      gcongr <;> linarith
    _ = δ * ((n : ℝ) ^ 2 / 4) := by ring
    _ ≤ δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      nlinarith

theorem pair_card (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  unfold Pair
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

theorem pair_card_cast (n : ℕ) :
    (Fintype.card (Pair n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [pair_card, Nat.cast_choose_two]

/-- A real logarithmic certificate implies the exact finite power certificate.
The only entropy premise here is a numerical inequality for the explicit
`(n+2)^(2n-1)` family, discharged eventually below. -/
theorem power_certificate_of_entropy (n N k : ℕ) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hk : ((1 / 3 : ℝ) + ε) * (N : ℝ) ≤ k)
    (he : (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) <
      (N : ℝ) * momentGap ε) :
    (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) * (3 + ε) ^ N <
      3 ^ N * (1 + ε) ^ k := by
  have ha : 0 < 1 + ε := by positivity
  have hb : 0 < 3 + ε := by positivity
  have hn0 : 0 < (n : ℝ) + 2 := by positivity
  have hc : (((2 * n - 1 : ℕ) : ℝ)) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hm : 0 < (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) := by positivity
  have hla : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hk hla
  have hdiv : Real.log ((3 + ε) / 3) = Real.log (3 + ε) - Real.log 3 :=
    Real.log_div (ne_of_gt hb) (by norm_num)
  have hlogM : Real.log ((((n + 2) ^ (2 * n - 1) : ℕ) : ℝ)) =
      (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Real.log_pow, hc]
  apply (Real.log_lt_log_iff
    (mul_pos hm (pow_pos hb N))
    (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 3) N) (pow_pos ha k))).mp
  rw [Real.log_mul (ne_of_gt hm) (pow_ne_zero _ (ne_of_gt hb)),
    Real.log_mul (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))
      (pow_ne_zero _ (ne_of_gt ha)),
    hlogM, Real.log_pow, Real.log_pow, Real.log_pow]
  unfold momentGap at he
  rw [hdiv] at he
  nlinarith

/-- The explicit power certificate is available for every sufficiently large
number of taxa, at every fixed agreement fraction strictly above one third. -/
theorem binet_certificate_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) *
          (3 + ε) ^ Fintype.card (Pair n) <
        3 ^ Fintype.card (Pair n) *
          (1 + ε) ^ ⌈((1 / 3 : ℝ) + ε) * (Fintype.card (Pair n) : ℝ)⌉₊ := by
  filter_upwards [prefix_entropy_eventually_lt (momentGap_pos hε),
    eventually_ge_atTop (1 : ℕ)] with n he hn
  apply power_certificate_of_entropy n (Fintype.card (Pair n)) _ hn hε
    (Nat.le_ceil _)
  rw [pair_card_cast]
  simpa only [mul_comm] using he

/-- Asymptotic sharp upper obstruction, for the actual expression profiles:
for every ε>0 and all sufficiently large n, some dense ternary binet input
has fewer than `(1/3+ε) * binom(n,2)` agreements with every n-leaf expression.
The passage from graph networks to expressions is the separately identified
published triangle-reduction bridge. -/
theorem asymptotic_third_obstruction {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ x : Word (Pair n),
      ∀ t : Expr n, t.leafCount = n →
        (agreement x t.profile : ℝ) <
          ((1 / 3 : ℝ) + ε) * (Fintype.card (Pair n) : ℝ) := by
  filter_upwards [binet_certificate_eventually hε] with n hn
  obtain ⟨x, hx⟩ := binet_obstruction n
    ⌈((1 / 3 : ℝ) + ε) * (Fintype.card (Pair n) : ℝ)⌉₊
    (1 + ε) (by linarith)
    (by simpa only [show (1 + ε) + 2 = 3 + ε by ring] using hn)
  refine ⟨x, fun t ht => ?_⟩
  exact Nat.lt_ceil.mp (hx t ht)

end ThinBinets
