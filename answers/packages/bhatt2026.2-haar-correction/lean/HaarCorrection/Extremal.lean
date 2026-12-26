import HaarCorrection.Defs

namespace HaarCorrection

@[simp] theorem forks_comb (N : ℕ) : forks (comb N) = N := by
  induction N with
  | zero => rfl
  | succ N ih => simpa [comb, forks] using congrArg Nat.succ ih

@[simp] theorem forks_eq_zero (t : Tree) : forks t = 0 ↔ t = .leaf := by
  cases t <;> simp [forks]

@[simp] theorem caterpillar_comb (N : ℕ) : Caterpillar (comb N) := by
  induction N with
  | zero => trivial
  | succ N ih => exact ⟨Or.inl rfl, trivial, ih⟩

theorem product_pos {f : ℕ → ℝ} (hf : ∀ k, 1 ≤ k → 0 < f k) (t : Tree) :
    0 < treeProduct f t := by
  induction t with
  | leaf => norm_num [treeProduct]
  | fork a b ia ib =>
      exact mul_pos (mul_pos (hf _ (by omega)) ia) ib

theorem chain_pos {f : ℕ → ℝ} (hf : ∀ k, 1 ≤ k → 0 < f k) (N : ℕ) :
    0 < chain f N := by
  induction N with
  | zero => norm_num [chain]
  | succ N ih => exact mul_pos (hf _ (by omega)) ih

theorem chain_multiply_le {f : ℕ → ℝ}
    (hf : ∀ k, 1 ≤ k → 0 < f k)
    (hm : ∀ a b, 1 ≤ a → a < b → f a < f b) (a b : ℕ) :
    chain f a * chain f b ≤ chain f (a + b) := by
  induction b with
  | zero => simp [chain]
  | succ b ih =>
      have hp := chain_pos hf (a + b)
      have hstep : f (b + 1) ≤ f (a + b + 1) := by
        by_cases ha : a = 0
        · simp [ha]
        · exact le_of_lt (hm _ _ (by omega) (by omega))
      calc
        chain f a * chain f (b + 1) =
            f (b + 1) * (chain f a * chain f b) := by simp [chain]; ring
        _ ≤ f (b + 1) * chain f (a + b) :=
          mul_le_mul_of_nonneg_left ih (le_of_lt (hf _ (by omega)))
        _ ≤ f (a + b + 1) * chain f (a + b) :=
          mul_le_mul_of_nonneg_right hstep (le_of_lt hp)
        _ = chain f (a + (b + 1)) := by simp only [← Nat.add_assoc, chain] <;> rfl

theorem chain_multiply_strict {f : ℕ → ℝ}
    (hf : ∀ k, 1 ≤ k → 0 < f k)
    (hm : ∀ a b, 1 ≤ a → a < b → f a < f b)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    chain f a * chain f b < chain f (a + b) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have hle := chain_multiply_le hf hm a j
  have hlt := hm (j + 1) (a + j + 1) (by omega) (by omega)
  calc
    chain f a * chain f (j + 1) =
        f (j + 1) * (chain f a * chain f j) := by simp [chain]; ring
    _ ≤ f (j + 1) * chain f (a + j) :=
      mul_le_mul_of_nonneg_left hle (le_of_lt (hf _ (by omega)))
    _ < f (a + j + 1) * chain f (a + j) :=
      mul_lt_mul_of_pos_right hlt (chain_pos hf _)
    _ = chain f (a + (j + 1)) := by simp only [← Nat.add_assoc, chain] <;> rfl

/-- The product version of the standard increasing-subtree-size extremum principle. -/
theorem product_le_chain {f : ℕ → ℝ}
    (hf : ∀ k, 1 ≤ k → 0 < f k)
    (hm : ∀ a b, 1 ≤ a → a < b → f a < f b) (t : Tree) :
    treeProduct f t ≤ chain f (forks t) := by
  induction t with
  | leaf => simp [treeProduct, forks, chain]
  | fork a b ia ib =>
      have hab : treeProduct f a * treeProduct f b ≤
          chain f (forks a) * chain f (forks b) :=
        mul_le_mul ia ib (le_of_lt (product_pos hf b)) (le_of_lt (chain_pos hf _))
      have hj := chain_multiply_le hf hm (forks a) (forks b)
      change f (forks a + forks b + 1) * treeProduct f a * treeProduct f b ≤
        f (forks a + forks b + 1) * chain f (forks a + forks b)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hab.trans hj)
        (le_of_lt (hf (forks a + forks b + 1) (by omega)))

theorem product_eq_chain_iff {f : ℕ → ℝ}
    (hf : ∀ k, 1 ≤ k → 0 < f k)
    (hm : ∀ a b, 1 ≤ a → a < b → f a < f b) (t : Tree) :
    treeProduct f t = chain f (forks t) ↔ Caterpillar t := by
  induction t with
  | leaf => simp [treeProduct, forks, chain, Caterpillar]
  | fork a b ia ib =>
      by_cases ha : a = .leaf
      · subst a
        have hp := hf (forks b + 1) (by omega)
        simp only [treeProduct, forks, Nat.zero_add, mul_one, chain, Caterpillar,
          true_or, true_and]
        constructor
        · intro h
          exact ib.mp (mul_left_cancel₀ (ne_of_gt hp) h)
        · intro h; rw [ib.mpr h]
      by_cases hb : b = .leaf
      · subst b
        have hp := hf (forks a + 1) (by omega)
        simp only [treeProduct, forks, Nat.add_zero, mul_one, chain, Caterpillar,
          or_true, true_and, and_true]
        constructor
        · intro h
          exact ia.mp (mul_left_cancel₀ (ne_of_gt hp) h)
        · intro h; rw [ia.mpr h]
      have hpa : 0 < forks a := by have := (forks_eq_zero a).not.mpr ha; omega
      have hpb : 0 < forks b := by have := (forks_eq_zero b).not.mpr hb; omega
      have hprod : treeProduct f a * treeProduct f b ≤
          chain f (forks a) * chain f (forks b) :=
        mul_le_mul (product_le_chain hf hm a) (product_le_chain hf hm b)
          (le_of_lt (product_pos hf b)) (le_of_lt (chain_pos hf _))
      have hstrict := chain_multiply_strict hf hm hpa hpb
      have hnode := hf (forks a + forks b + 1) (by omega)
      have hne : treeProduct f (.fork a b) ≠ chain f (forks (.fork a b)) := by
        change f (forks a + forks b + 1) * treeProduct f a * treeProduct f b ≠
          f (forks a + forks b + 1) * chain f (forks a + forks b)
        apply ne_of_lt
        simpa only [mul_assoc] using mul_lt_mul_of_pos_left
          (hprod.trans_lt hstrict) hnode
      simp [hne, Caterpillar, ha, hb]

theorem two_pow_gt_one {k : ℕ} (hk : 1 ≤ k) : 1 < (2 : ℝ) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  nlinarith

theorem factor_pos (k : ℕ) (hk : 1 ≤ k) : 0 < factor k := by
  unfold factor
  apply div_pos (sub_pos.mpr (two_pow_gt_one hk))
  exact_mod_cast (show 0 < k by omega)

theorem factor_succ_lt (k : ℕ) (hk : 1 ≤ k) : factor k < factor (k + 1) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  unfold factor
  apply (div_lt_div_iff₀ hk0 (by positivity : (0 : ℝ) < (k + 1 : ℕ))).2
  push_cast
  rw [pow_succ]
  nlinarith [mul_nonneg (sub_nonneg.mpr hkr) (le_of_lt hpow)]

theorem factor_strict (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) : factor a < factor b := by
  induction b with
  | zero => omega
  | succ b ih =>
      by_cases h : a = b
      · subst b; exact factor_succ_lt a ha
      · exact lt_trans (ih (by omega)) (factor_succ_lt b (by omega))

theorem haar_pos (t : Tree) : 0 < haar t := by
  exact product_pos (fun k hk => inv_pos.mpr (sub_pos.mpr (two_pow_gt_one hk))) t

theorem rawYule_pos (t : Tree) : 0 < rawYule t := by
  apply product_pos
  intro k hk
  apply inv_pos.mpr
  exact_mod_cast (show 0 < k by omega)

theorem normalizer_pos (N : ℕ) : 0 < normalizer N := by
  unfold normalizer
  apply div_pos (by positivity)
  exact_mod_cast Nat.factorial_pos (N + 1)

theorem ratio_product (t : Tree) : rawYule t = treeProduct factor t * haar t := by
  induction t with
  | leaf => norm_num [rawYule, haar, treeProduct]
  | fork a b ia ib =>
      have hpow : (2 : ℝ) ^ (forks a + forks b + 1) - 1 ≠ 0 :=
        ne_of_gt (sub_pos.mpr (two_pow_gt_one (by omega)))
      have hk : ((forks a + forks b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      change ((forks a + forks b + 1 : ℕ) : ℝ)⁻¹ * rawYule a * rawYule b =
        (factor (forks a + forks b + 1) * treeProduct factor a * treeProduct factor b) *
        (((2 : ℝ) ^ (forks a + forks b + 1) - 1)⁻¹ * haar a * haar b)
      rw [ia, ib]
      unfold factor
      field_simp [hpow, hk]
      <;> ring

theorem likelihood_ratio (t : Tree) :
    yule t / haar t = normalizer (forks t) * treeProduct factor t := by
  rw [yule, ratio_product]
  field_simp [ne_of_gt (haar_pos t)]

/-- Sharp all-size envelope for the actual Haar and Yule mass formulas. -/
theorem likelihood_le_envelope (t : Tree) :
    yule t / haar t ≤ envelope (forks t) := by
  rw [likelihood_ratio, envelope]
  exact mul_le_mul_of_nonneg_left (product_le_chain factor_pos factor_strict t)
    (le_of_lt (normalizer_pos _))

theorem likelihood_eq_envelope_iff (t : Tree) :
    yule t / haar t = envelope (forks t) ↔ Caterpillar t := by
  rw [likelihood_ratio, envelope]
  have hp := normalizer_pos (forks t)
  constructor
  · intro h
    apply (product_eq_chain_iff factor_pos factor_strict t).mp
    exact mul_left_cancel₀ (ne_of_gt hp) h
  · intro h
    rw [(product_eq_chain_iff factor_pos factor_strict t).mpr h]

theorem product_caterpillar (f : ℕ → ℝ) (t : Tree) (ht : Caterpillar t) :
    treeProduct f t = chain f (forks t) := by
  induction t with
  | leaf => rfl
  | fork a b ia ib =>
      rcases ht with ⟨h, ha, hb⟩
      rcases h with h | h
      · subst a; simpa [treeProduct, forks, chain] using congrArg
          (fun z => f (forks b + 1) * z) (ib hb)
      · subst b; simpa [treeProduct, forks, chain] using congrArg
          (fun z => f (forks a + 1) * z) (ia ha)

theorem envelope_pos (N : ℕ) : 0 < envelope N :=
  mul_pos (normalizer_pos N) (chain_pos factor_pos N)

theorem mersenne_pos (N : ℕ) : 0 < mersenne N := by
  induction N with
  | zero => norm_num [mersenne]
  | succ N ih => exact mul_pos (sub_pos.mpr (two_pow_gt_one (by omega))) ih

theorem chain_factor_formula (N : ℕ) :
    chain factor N = mersenne N / (Nat.factorial N : ℝ) := by
  induction N with
  | zero => norm_num [chain, mersenne]
  | succ N ih =>
      have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hf : (Nat.factorial N : ℝ) ≠ 0 := by positivity
      rw [chain, ih, factor, mersenne, Nat.factorial_succ]
      push_cast
      field_simp [hN, hf]
      <;> ring

theorem envelope_formula (N : ℕ) :
    envelope N = (2 : ℝ) ^ N * HaarCorrection.mersenne N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ)) := by
  rw [envelope, normalizer, chain_factor_formula]
  ring

theorem rawYule_comb (N : ℕ) : rawYule (comb N) = (Nat.factorial N : ℝ)⁻¹ := by
  induction N with
  | zero => norm_num [rawYule, comb, treeProduct]
  | succ N ih =>
      simp only [comb, rawYule, treeProduct, forks, forks_comb, Nat.zero_add,
        mul_one, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
      change ((N + 1 : ℕ) : ℝ)⁻¹ * rawYule (comb N) =
        (Nat.factorial N : ℝ)⁻¹ * ((N + 1 : ℕ) : ℝ)⁻¹
      rw [ih, mul_comm]

theorem yule_comb_formula (N : ℕ) :
    yule (comb N) = (2 : ℝ) ^ N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ)) := by
  rw [yule, forks_comb, rawYule_comb, normalizer]
  ring

theorem yule_caterpillar_formula (t : Tree) (ht : Caterpillar t) :
    yule t = (2 : ℝ) ^ forks t /
      ((Nat.factorial (forks t + 1) : ℝ) * (Nat.factorial (forks t) : ℝ)) := by
  have heq : rawYule t = rawYule (comb (forks t)) := by
    rw [rawYule, product_caterpillar _ t ht, rawYule,
      product_caterpillar _ _ (caterpillar_comb _), forks_comb]
  rw [yule, heq]
  simpa only [yule, forks_comb] using yule_comb_formula (forks t)

theorem triangle_identity (N : ℕ) : 2 * triangle N = N * (N + 1) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [triangle]; nlinarith

theorem scaled_mersenne_lower (N : ℕ) :
    (2 : ℝ) ^ triangle N ≤ (2 : ℝ) ^ N * mersenne N := by
  induction N with
  | zero => norm_num [triangle, mersenne]
  | succ N ih =>
      have htwo : (2 : ℝ) ≤ 2 ^ (N + 1) := by
        have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N)
        rw [pow_succ]; nlinarith
      have hmp := mersenne_pos N
      have hpow : 0 < (2 : ℝ) ^ N := by positivity
      have hmul := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 2 ^ (N + 1) by positivity)
      rw [triangle, show triangle N + N + 1 = triangle N + (N + 1) by omega,
        pow_add, mersenne]
      rw [pow_succ (2:ℝ) N] at hmul htwo ⊢
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 ^ N * 2 - 2 by linarith)
        (le_of_lt (mul_pos hpow hmp))]

theorem envelope_explicit_lower (N : ℕ) :
    (2 : ℝ) ^ triangle N /
        ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ)) ≤ envelope N := by
  rw [envelope_formula]
  exact div_le_div_of_nonneg_right (scaled_mersenne_lower N) (by positivity)

end HaarCorrection
