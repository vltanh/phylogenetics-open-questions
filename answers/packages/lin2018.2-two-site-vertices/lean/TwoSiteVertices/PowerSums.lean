import Mathlib

/-! Elementary integer separation lemmas for the explicit caterpillar heights.
These are source-reviewed draft proofs; no compilation is asserted. -/

namespace TwoSiteVertices

/-- Two powers strictly below the top exponent cannot reach the top power
when the base is at least three. -/
theorem two_powers_below_top {q N a b : ℕ} (hq : 3 ≤ q)
    (ha : a < N) (hb : b < N) : q ^ a + q ^ b < q ^ N := by
  have hN : 1 ≤ N := by omega
  have hqa : q ^ a ≤ q ^ (N - 1) :=
    pow_le_pow_right₀ (by omega : 1 ≤ q) (by omega : a ≤ N - 1)
  have hqb : q ^ b ≤ q ^ (N - 1) :=
    pow_le_pow_right₀ (by omega : 1 ≤ q) (by omega : b ≤ N - 1)
  have hp : 0 < q ^ (N - 1) := pow_pos (by omega : 0 < q) _
  have hlt : 2 * q ^ (N - 1) < q * q ^ (N - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega : 2 < q) hp
  have hstep : q ^ N = q ^ (N - 1) * q := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    exact pow_succ q (N - 1)
  rw [hstep]
  nlinarith

/-- Among exponents in `[1,N]`, the sum of the two endpoint powers has
only its two evident ordered representations. -/
theorem endpoint_power_sum_unique {q N a b : ℕ} (hq : 3 ≤ q)
    (ha : 1 ≤ a) (haN : a ≤ N) (hb : 1 ≤ b) (hbN : b ≤ N)
    (hsum : q ^ a + q ^ b = q + q ^ N) :
    (a = 1 ∧ b = N) ∨ (a = N ∧ b = 1) := by
  have hinj : Function.Injective (fun t : ℕ => q ^ t) :=
    (pow_right_strictMono₀ (by omega : 1 < q)).injective
  by_cases haeq : a = N
  · have hpow : q ^ b = q ^ 1 := by
      rw [haeq] at hsum
      simpa only [pow_one] using (show q ^ b = q by omega)
    exact Or.inr ⟨haeq, hinj hpow⟩
  · have hbeq : b = N := by
      by_contra hbne
      have hlt := two_powers_below_top hq
        (show a < N by omega) (show b < N by omega)
      omega
    have hpow : q ^ a = q ^ 1 := by
      rw [hbeq] at hsum
      simpa only [pow_one] using (show q ^ a = q by omega)
    exact Or.inl ⟨hinj hpow, hbeq⟩

/-- Quotient and remainder separate two bounded lower-order contributions. -/
theorem scaled_sum_separation {K a a' b b' : ℕ} (hK : 0 < K)
    (ha : a < K) (ha' : a' < K)
    (heq : K * b + a = K * b' + a') : a = a' ∧ b = b' := by
  have hmod := congrArg (fun z : ℕ => z % K) heq
  have haa : a = a' := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul,
      Nat.zero_mod, zero_add, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using hmod
  refine ⟨haa, ?_⟩
  have hmul : K * b = K * b' := by omega
  exact mul_left_cancel₀ (Nat.ne_of_gt hK) hmul

end TwoSiteVertices
