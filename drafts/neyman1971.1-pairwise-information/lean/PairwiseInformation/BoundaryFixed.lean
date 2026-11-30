import PairwiseInformation.Boundary

/-! Complete sufficiency classification at each fixed sample length, including
arbitrary parameter-dependent zero supports. -/
namespace PairwiseInformation

theorem likelihood_product (p q : Weights) (z : Counts) :
    likelihood p z * likelihood q z =
      (p.a * q.a) ^ z.a * (p.b * q.b) ^ z.b * (p.c * q.c) ^ z.c *
        (p.d * q.d) ^ z.d * (p.e * q.e) ^ z.e := by
  simp only [likelihood, mul_pow]
  ring

theorem likelihood_product_zero_of_disjoint {p q : Weights}
    (hD : DisjointSupport p q) (z : Counts) (hz : 0 < (summary z).n) :
    likelihood p z * likelihood q z = 0 := by
  rcases hD with ⟨ha, hb, hc, hd, he⟩
  rw [likelihood_product, ha, hb, hc, hd, he]
  have h : z.a ≠ 0 ∨ z.b ≠ 0 ∨ z.c ≠ 0 ∨ z.d ≠ 0 ∨ z.e ≠ 0 := by
    simp only [summary] at hz
    omega
  rcases h with h | h | h | h | h
  · simp [zero_pow h]
  · simp [zero_pow h]
  · simp [zero_pow h]
  · simp [zero_pow h]
  · simp [zero_pow h]

/-- Padding a single cubic move by any common nonzero-likelihood count vector
recovers the cubic equation at the prescribed length. -/
theorem cubic_of_compatible_padding {p q : Weights} {n : ℕ}
    (h : CrossCompatibleAt p q n) (z : Counts)
    (hz : (summary z).n + 3 = n) (hL : likelihood p z * likelihood q z ≠ 0) :
    CubicCompatible p q := by
  have hx : (summary (addSingletons z 1)).n = n := by
    simp only [summary, addSingletons] at hz ⊢
    omega
  have hxy : summary (addSingletons z 1) = summary (addEqualDifferent z 1) := by
    ext <;> simp only [summary, addSingletons, addEqualDifferent] <;> omega
  have hh := h _ _ hx hxy
  simp only [likelihood_addSingletons, likelihood_addEqualDifferent, pow_one] at hh
  apply mul_left_cancel₀ hL
  change (likelihood p z * likelihood q z) *
      (threeSingletons p * equalAndDifferent q) =
    (likelihood p z * likelihood q z) * (threeSingletons q * equalAndDifferent p)
  nlinarith only [hh]

/-- If the cubic equation fails, fixed-length compatibility forces the two
models to have disjoint supports. No sign assumption is needed here. -/
theorem disjoint_of_compatible_not_cubic {p q : Weights} {n : ℕ}
    (hn : 3 ≤ n) (h : CrossCompatibleAt p q n) (hC : ¬ CubicCompatible p q) :
    DisjointSupport p q := by
  have hz (z : Counts) (hzn : (summary z).n + 3 = n) :
      likelihood p z * likelihood q z = 0 := by
    by_contra hL
    exact hC (cubic_of_compatible_padding h z hzn hL)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals apply eq_zero_of_pow_eq_zero (n := n - 3)
  · have h0 := hz ⟨n - 3, 0, 0, 0, 0⟩ (by simp only [summary]; omega)
    simpa [likelihood, mul_pow] using h0
  · have h0 := hz ⟨0, n - 3, 0, 0, 0⟩ (by simp only [summary]; omega)
    simpa [likelihood, mul_pow] using h0
  · have h0 := hz ⟨0, 0, n - 3, 0, 0⟩ (by simp only [summary]; omega)
    simpa [likelihood, mul_pow] using h0
  · have h0 := hz ⟨0, 0, 0, n - 3, 0⟩ (by simp only [summary]; omega)
    simpa [likelihood, mul_pow] using h0
  · have h0 := hz ⟨0, 0, 0, 0, n - 3⟩ (by simp only [summary]; omega)
    simpa [likelihood, mul_pow] using h0

/-- At every positive multiple of three, no support exception is possible. -/
theorem cubic_of_compatible_multiple_three {p q : Weights}
    (hp : Nonnegative p) (hq : Nonnegative q) {n : ℕ}
    (hn : 3 ≤ n) (hn3 : 3 ∣ n) (h : CrossCompatibleAt p q n) :
    CubicCompatible p q := by
  obtain ⟨k, hk⟩ := hn3
  have hk0 : k ≠ 0 := by omega
  let z : Counts := ⟨0, 0, 0, 0, 0⟩
  have hx : (summary (addSingletons z k)).n = n := by
    simp only [summary, addSingletons, z]
    omega
  have hxy : summary (addSingletons z k) = summary (addEqualDifferent z k) := by
    ext <;> simp only [summary, addSingletons, addEqualDifferent, z] <;> omega
  have hh := h _ _ hx hxy
  have hpow : (threeSingletons p * equalAndDifferent q) ^ k =
      (threeSingletons q * equalAndDifferent p) ^ k := by
    rw [likelihood_addSingletons, likelihood_addEqualDifferent,
      likelihood_addSingletons, likelihood_addEqualDifferent] at hh
    simpa only [likelihood, z, pow_zero, mul_one, one_mul, mul_pow] using hh
  rcases hp with ⟨hpa, hpb, hpc, hpd, hpe⟩
  rcases hq with ⟨hqa, hqb, hqc, hqd, hqe⟩
  have hleft : 0 ≤ threeSingletons p * equalAndDifferent q := by
    unfold threeSingletons equalAndDifferent
    positivity
  have hright : 0 ≤ threeSingletons q * equalAndDifferent p := by
    unfold threeSingletons equalAndDifferent
    positivity
  exact (pow_left_inj₀ hleft hright hk0).mp hpow

theorem ordered_cross_of_disjoint {p q : Weights} {n : ℕ}
    (hD : DisjointSupport p q) (hn3 : ¬ 3 ∣ n)
    (x y : Counts) (hx : (summary x).n = n) (hxy : summary x = summary y)
    (ha : x.a ≤ y.a) :
    likelihood p x * likelihood q y = likelihood q x * likelihood p y := by
  obtain ⟨z, k, rfl, rfl⟩ := ordered_fibre_normal_form x y hxy ha
  have hz : 0 < (summary z).n := by
    by_contra hpos
    have hz0 : (summary z).n = 0 := Nat.eq_zero_of_not_pos hpos
    apply hn3
    refine ⟨k, ?_⟩
    simp only [summary, addSingletons] at hx hz0
    omega
  have hL := likelihood_product_zero_of_disjoint hD z hz
  rw [likelihood_addSingletons, likelihood_addEqualDifferent,
    likelihood_addSingletons, likelihood_addEqualDifferent]
  calc
    _ = (likelihood p z * likelihood q z) *
        ((threeSingletons p) ^ k * (equalAndDifferent q) ^ k) := by ring
    _ = 0 := by rw [hL, zero_mul]
    _ = (likelihood p z * likelihood q z) *
        ((threeSingletons q) ^ k * (equalAndDifferent p) ^ k) := by rw [hL, zero_mul]
    _ = _ := by ring

theorem compatible_of_disjoint {p q : Weights} {n : ℕ}
    (hD : DisjointSupport p q) (hn3 : ¬ 3 ∣ n) : CrossCompatibleAt p q n := by
  intro x y hx hxy
  by_cases ha : x.a ≤ y.a
  · exact ordered_cross_of_disjoint hD hn3 x y hx hxy ha
  · have hy : (summary y).n = n := by rw [← hxy]; exact hx
    have hh := ordered_cross_of_disjoint hD hn3 y x hy hxy.symm (by omega)
    nlinarith only [hh]

/-- Complete fixed-length classification for two nonnegative models. -/
theorem cross_compatible_iff_cubic_or_disjoint {p q : Weights}
    (hp : Nonnegative p) (hq : Nonnegative q) (n : ℕ) (hn : 3 ≤ n) :
    CrossCompatibleAt p q n ↔
      CubicCompatible p q ∨ (¬ 3 ∣ n ∧ DisjointSupport p q) := by
  constructor
  · intro h
    by_cases hC : CubicCompatible p q
    · exact Or.inl hC
    · refine Or.inr ⟨?_, disjoint_of_compatible_not_cubic hn h hC⟩
      intro hn3
      exact hC (cubic_of_compatible_multiple_three hp hq hn hn3 h)
  · intro h
    rcases h with hC | ⟨hn3, hD⟩
    · intro x y _ hxy
      exact cross_of_cubic p q hC x y hxy
    · exact compatible_of_disjoint hD hn3

/-- Complete fixed-length sufficiency criterion for arbitrary nonnegative families. -/
theorem sufficient_iff_cubic_or_disjoint {Θ : Type*} (p : Θ → Weights)
    (hp : ∀ θ, Nonnegative (p θ)) (n : ℕ) (hn : 3 ≤ n) :
    RatioSufficientAt p n ↔ ∀ θ η,
      CubicCompatible (p θ) (p η) ∨ (¬ 3 ∣ n ∧ DisjointSupport (p θ) (p η)) := by
  constructor
  · intro h θ η
    exact (cross_compatible_iff_cubic_or_disjoint (hp θ) (hp η) n hn).mp (h θ η)
  · intro h θ η
    exact (cross_compatible_iff_cubic_or_disjoint (hp θ) (hp η) n hn).mpr (h θ η)

/-- All sample lengths, including zero, one, and two, with no support restriction. -/
theorem sufficient_all_supports {Θ : Type*} (p : Θ → Weights)
    (hp : ∀ θ, Nonnegative (p θ)) (n : ℕ) :
    RatioSufficientAt p n ↔ n < 3 ∨ ∀ θ η,
      CubicCompatible (p θ) (p η) ∨ (¬ 3 ∣ n ∧ DisjointSupport (p θ) (p η)) := by
  by_cases hn : n < 3
  · exact ⟨fun _ => Or.inl hn, fun _ => sufficient_short p n hn⟩
  · have hn3 : 3 ≤ n := by omega
    constructor
    · intro h
      exact Or.inr ((sufficient_iff_cubic_or_disjoint p hp n hn3).mp h)
    · intro h
      rcases h with h | h
      · exact (hn h).elim
      · exact (sufficient_iff_cubic_or_disjoint p hp n hn3).mpr h

/-- A normalized two-model example whose compatibility is periodic in sample length. -/
theorem disjoint_boundary_periodicity (n : ℕ) (hn : 3 ≤ n) :
    CrossCompatibleAt ⟨0, 1 / 3, 1 / 3, 1 / 3, 0⟩
      ⟨1 / 2, 0, 0, 0, 1 / 2⟩ n ↔ ¬ 3 ∣ n := by
  rw [cross_compatible_iff_cubic_or_disjoint
    (by norm_num [Nonnegative]) (by norm_num [Nonnegative]) n hn]
  norm_num [CubicCompatible, threeSingletons, equalAndDifferent, DisjointSupport]

end PairwiseInformation
