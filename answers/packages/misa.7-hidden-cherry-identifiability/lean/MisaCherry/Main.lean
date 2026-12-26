import MisaCherry.Defs

open scoped BigOperators

namespace MisaCherry

theorem attenuation_add (x y : ℝ) : attenuation (x + y) = attenuation x * attenuation y := by
  unfold attenuation
  rw [show -4 * (x + y) / 3 = -4 * x / 3 + -4 * y / 3 by ring, Real.exp_add]

/-- Paper Proposition 1: the physical cherry distances give the response polynomial. -/
theorem cherry_model (k : ℕ) (r t a b : ℝ) :
    mixturePower k (r + t + a) (r + t + b) (a + b) =
      response k (attenuation t) (attenuation a) (attenuation b) (attenuation r) := by
  unfold mixturePower response
  rw [show ((r + t + a) + (r + t + b) + (a + b)) / 2 = r + t + a + b by ring]
  simp only [attenuation_add]
  congr 2 <;> ring

theorem admissible_product {u a b : ℝ} (h : Admissible u a b) :
    0 < a * b ∧ a * b ≤ 1 := by
  rcases h with ⟨hu, hu1, ha, ha1, hb, hb1⟩
  exact ⟨mul_pos ha hb, by nlinarith⟩

theorem denominator_pos (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < denominator k p := by
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + 3 * p)
    (by linarith : 1 + 3 * p ≤ 4) k
  have hf : (0 : ℝ) < 4 ^ k := by positivity
  unfold denominator
  linarith

theorem response_pos (k : ℕ) {u a b z : ℝ} (h : Admissible u a b) (hz : 0 ≤ z) :
    0 < response k u a b z := by
  have hab := admissible_product h
  have hD := denominator_pos k hab.1.le hab.2
  rcases h with ⟨hu, hu1, ha, ha1, hb, hb1⟩
  have habA : a * b ≤ a := by nlinarith
  have hleft : 0 ≤ 1 + 3 * u * (a * b) * z := by positivity
  have hright : 0 < (1 + 3 * u * b * z) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_left habA (show 0 ≤ 3 * u * z by positivity)
  have hpow := pow_le_pow_left₀ hleft
    (show 1 + 3 * u * (a * b) * z ≤ 1 + 3 * u * a * z by nlinarith) k
  unfold response
  exact div_pos (by nlinarith) hD

theorem observation_eq_iff {k : ℕ} (hk : 0 < k) {u a b v c d z : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d) (hz : 0 ≤ z) :
    observation k u a b z = observation k v c d z ↔
      response k u a b z = response k v c d z := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  unfold observation
  rw [sub_right_inj]
  exact Real.rpow_left_inj (response_pos k h hz).le (response_pos k h' hz).le
    (one_div_ne_zero hkR)

private theorem binomial_eval (k : ℕ) (v z : ℝ) :
    (1 + 3 * v * z) ^ k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * 3 ^ j * v ^ j * z ^ j := by
  rw [add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [one_pow, mul_one, mul_pow]
  ring

/-- Paper Proposition 1: this is a polynomial in the known reference attenuation. -/
theorem profile_eval (k : ℕ) (u a b z : ℝ) :
    (profile k u a b).eval z = response k u a b z := by
  simp only [profile, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    coefficient, moment]
  unfold response
  rw [show 3 * u * a * z = 3 * (u * a) * z by ring,
      show 3 * u * b * z = 3 * (u * b) * z by ring,
      show 3 * u * (a * b) * z = 3 * (u * (a * b)) * z by ring]
  rw [binomial_eval, binomial_eval, binomial_eval]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mul_pow]
  ring

theorem profile_degree (k : ℕ) (u a b : ℝ) :
    (profile k u a b).natDegree ≤ k := by
  unfold profile
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem profile_coefficient (k : ℕ) (u a b : ℝ) {j : ℕ} (hj : j ≤ k) :
    (profile k u a b).coeff j = coefficient k u a b j := by
  classical
  simp [profile, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Nat.lt_succ_of_le hj]

theorem coefficient_zero (k : ℕ) (u a b : ℝ) :
    coefficient k u a b 0 = 2 / denominator k (a * b) := by
  simp [coefficient, moment]

/-- The quadratic identity that turns the inverse problem into a positive root. -/
theorem moment_identity (u a b : ℝ) :
    moment u a b 2 = (moment u a b 1) ^ 2 +
      2 * (a * b) * (moment u a b 1 * u - u ^ 2) := by
  simp only [moment, pow_one]
  ring

theorem first_moment_le {u a b : ℝ} (h : Admissible u a b) :
    0 < moment u a b 1 ∧ moment u a b 1 ≤ u := by
  rcases h with ⟨hu, hu1, ha, ha1, hb, hb1⟩
  have hab : a * b ≤ a := by nlinarith
  have hs : a + b - a * b ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
  constructor
  · simpa [moment] using mul_pos hu (show 0 < a + b - a * b by linarith)
  · simpa [moment] using mul_le_mul_of_nonneg_left hs hu.le

private theorem unordered_of_sum_product {a b c d : ℝ}
    (hs : a + b = c + d) (hp : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hf : (a - c) * (a - d) = 0 := by
    calc
      _ = a * (a + b - c - d) + (c * d - a * b) := by ring
      _ = 0 := by rw [hs, hp]; ring
  rcases mul_eq_zero.mp hf with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

/-- Paper Theorem 2: product and two moments identify the entire hidden cherry. -/
theorem moments_identify {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (hp : a * b = c * d)
    (h1 : moment u a b 1 = moment v c d 1)
    (h2 : moment u a b 2 = moment v c d 2) : SameCherry u a b v c d := by
  have hp0 := (admissible_product h).1
  have hbound := (first_moment_le h).2
  have hv : 0 < v := h'.1
  have hu : 0 < u := h.1
  have hquad : 2 * (a * b) *
      ((moment u a b 1 * u - u ^ 2) - (moment u a b 1 * v - v ^ 2)) = 0 := by
    rw [moment_identity, moment_identity, ← hp, ← h1] at h2
    linarith
  have hdiff : (moment u a b 1 * u - u ^ 2) -
      (moment u a b 1 * v - v ^ 2) = 0 :=
    (mul_eq_zero.mp hquad).resolve_left (ne_of_gt (by positivity))
  have hfactor : (u - v) * (moment u a b 1 - u - v) = 0 := by nlinarith
  have hneg : moment u a b 1 - u - v < 0 := by linarith
  have huv : u = v := sub_eq_zero.mp
    ((mul_eq_zero.mp hfactor).resolve_right (ne_of_lt hneg))
  have hs : a + b = c + d := by
    simp only [moment, pow_one] at h1
    rw [← huv, ← hp] at h1
    have hh := (mul_left_cancel₀ (ne_of_gt hu) h1)
    linarith
  exact ⟨huv, unordered_of_sum_product hs hp⟩

/-- Paper Theorem 2: the inverse stem formula is unique, with a nonnegative radicand. -/
theorem stem_inverse {u a b : ℝ} (h : Admissible u a b) :
    u = (moment u a b 1 + Real.sqrt ((moment u a b 1) ^ 2 +
      2 * ((moment u a b 1) ^ 2 - moment u a b 2) / (a * b))) / 2 := by
  have hp : a * b ≠ 0 := ne_of_gt (admissible_product h).1
  have hbound := (first_moment_le h).2
  have hu : 0 < u := h.1
  have hrad : (moment u a b 1) ^ 2 +
      2 * ((moment u a b 1) ^ 2 - moment u a b 2) / (a * b) =
      (2 * u - moment u a b 1) ^ 2 := by
    rw [moment_identity]
    have hnum : 2 * ((moment u a b 1) ^ 2 -
        ((moment u a b 1) ^ 2 + 2 * (a * b) * (moment u a b 1 * u - u ^ 2))) =
        (4 * (u ^ 2 - moment u a b 1 * u)) * (a * b) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hp]
    ring
  rw [hrad, Real.sqrt_sq (by linarith)]
  ring

private theorem product_of_constant {k : ℕ} (hk : 0 < k)
    {u a b v c d : ℝ} (h : Admissible u a b) (h' : Admissible v c d)
    (hc : coefficient k u a b 0 = coefficient k v c d 0) : a * b = c * d := by
  have hab := admissible_product h
  have hcd := admissible_product h'
  have hD := denominator_pos k hab.1.le hab.2
  have hD' := denominator_pos k hcd.1.le hcd.2
  simp only [coefficient_zero] at hc
  have heq := (div_eq_div_iff (ne_of_gt hD) (ne_of_gt hD')).mp hc
  have hpow : (1 + 3 * (a * b)) ^ k = (1 + 3 * (c * d)) ^ k := by
    unfold denominator at heq
    nlinarith
  have hh := (pow_left_inj₀ (by linarith [hab.1] : 0 ≤ 1 + 3 * (a * b))
    (by linarith [hcd.1] : 0 ≤ 1 + 3 * (c * d)) (Nat.ne_of_gt hk)).mp hpow
  linarith

private theorem moment_of_coefficient {k j : ℕ} (hj : j ≤ k)
    {u a b v c d : ℝ} (h : Admissible u a b)
    (hp : a * b = c * d)
    (hc : coefficient k u a b j = coefficient k v c d j) :
    moment u a b j = moment v c d j := by
  have hab := admissible_product h
  have hD := denominator_pos k hab.1.le hab.2
  have hn : (0 : ℝ) < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hf : (0 : ℝ) < 2 / denominator k (a * b) * (k.choose j : ℝ) * 3 ^ j := by
    positivity
  unfold coefficient at hc
  rw [← hp] at hc
  exact mul_left_cancel₀ (ne_of_gt hf) hc

/-- Paper Theorem 2: equal response polynomials identify the cherry up to label exchange. -/
theorem profile_identifies {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (heq : profile k u a b = profile k v c d) : SameCherry u a b v c d := by
  have hc (j : ℕ) (hj : j ≤ k) : coefficient k u a b j = coefficient k v c d j := by
    simpa only [profile_coefficient k u a b hj, profile_coefficient k v c d hj]
      using congrArg (fun p : Polynomial ℝ => p.coeff j) heq
  have hp := product_of_constant (by omega : 0 < k) h h' (hc 0 (by omega))
  exact moments_identify h h' hp
    (moment_of_coefficient (by omega : 1 ≤ k) h hp (hc 1 (by omega)))
    (moment_of_coefficient hk h hp (hc 2 hk))

theorem response_swap (k : ℕ) (u a b z : ℝ) :
    response k u a b z = response k u b a z := by
  unfold response denominator
  ring

theorem pendant_inverse (a b : ℝ) :
    ((a + b + Real.sqrt ((a + b) ^ 2 - 4 * (a * b))) / 2 = max a b) ∧
    ((a + b - Real.sqrt ((a + b) ^ 2 - 4 * (a * b))) / 2 = min a b) := by
  rw [show (a + b) ^ 2 - 4 * (a * b) = (a - b) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> ring

theorem product_inverse {k : ℕ} (hk : 0 < k) {u a b : ℝ} (h : Admissible u a b) :
    a * b = (Real.rpow (3 * (4 : ℝ) ^ k - 2 / coefficient k u a b 0)
      (1 / (k : ℝ)) - 1) / 3 := by
  have hab := admissible_product h
  have hD := denominator_pos k hab.1.le hab.2
  have hrecip : (2 : ℝ) / (2 / denominator k (a * b)) = denominator k (a * b) := by
    field_simp [ne_of_gt hD]
  rw [coefficient_zero, hrecip]
  rw [show 3 * (4 : ℝ) ^ k - denominator k (a * b) = (1 + 3 * (a * b)) ^ k by
    unfold denominator
    ring]
  have hinv : Real.rpow ((1 + 3 * (a * b)) ^ k) (k : ℝ)⁻¹ = 1 + 3 * (a * b) :=
    Real.pow_rpow_inv_natCast (by linarith [hab.1]) (Nat.ne_of_gt hk)
  rw [one_div, hinv]
  ring

/-- Paper Theorem 4: k+1 distinct radii suffice; the number of references is unbounded. -/
theorem finite_reference_identifies {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (Z : Finset ℝ) (hcard : k < Z.card)
    (hobs : ∀ z ∈ Z, response k u a b z = response k v c d z) :
    SameCherry u a b v c d := by
  apply profile_identifies hk h h'
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ Z
  · intro z hz
    simpa only [profile_eval] using hobs z hz
  · exact lt_of_le_of_lt (max_le (profile_degree _ _ _ _) (profile_degree _ _ _ _)) hcard

theorem observed_reference_identifies {k : ℕ} (hk : 2 ≤ k) {u a b v c d : ℝ}
    (h : Admissible u a b) (h' : Admissible v c d)
    (Z : Finset ℝ) (hcard : k < Z.card) (hZ : ∀ z ∈ Z, 0 ≤ z)
    (hobs : ∀ z ∈ Z, observation k u a b z = observation k v c d z) :
    SameCherry u a b v c d := by
  apply finite_reference_identifies hk h h' Z hcard
  intro z hz
  exact (observation_eq_iff (by omega) h h' (hZ z hz)).mp (hobs z hz)

/-- Paper Proposition 5: at k=1 the full profile contains just these two invariants. -/
theorem response_one (u a b z : ℝ) :
    response 1 u a b z = (2 + 6 * (u * (a + b - a * b)) * z) / (11 - 3 * (a * b)) := by
  unfold response denominator
  norm_num
  congr 1 <;> ring

theorem one_invariants_equal {u a b v c d : ℝ}
    (hp : a * b = c * d) (hm : u * (a + b - a * b) = v * (c + d - c * d))
    (z : ℝ) : response 1 u a b z = response 1 v c d z := by
  rw [response_one, response_one, hm, hp]

/-- Two positive-branch cherries with identical responses at every reference radius. -/
theorem positive_one_collision :
    Admissible (9 / 10 : ℝ) (9 / 10) (9 / 10) ∧
    Admissible (16929 / 18860 : ℝ) (19 / 20) (81 / 95) ∧
    ¬ SameCherry (9 / 10 : ℝ) (9 / 10) (9 / 10) (16929 / 18860) (19 / 20) (81 / 95) ∧
    ∀ z : ℝ, response 1 (9 / 10) (9 / 10) (9 / 10) z =
      response 1 (16929 / 18860) (19 / 20) (81 / 95) z := by
  refine ⟨by norm_num [Admissible], by norm_num [Admissible],
    by norm_num [SameCherry], ?_⟩
  intro z
  apply one_invariants_equal <;> norm_num

end MisaCherry
