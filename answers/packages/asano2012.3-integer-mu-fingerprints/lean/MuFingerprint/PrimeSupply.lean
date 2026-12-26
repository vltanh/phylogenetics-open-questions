module

public import MuFingerprint.Defs

@[expose] public section

/-!
# An explicit polynomial bound for a prime pool

The numerical estimate uses Mathlib's elementary Chebyshev lower bound. It
does not assume the prime number theorem or a prime-generation oracle.
-/

namespace MuFingerprint

/-- There are enough primes below a quadratic bound to choose `4 * M`
distinct odd primes. This count includes the prime 2, leaving a surplus of
at least three after it is removed. -/
theorem prime_supply_quadratic (M : ℕ) :
    4 * (M + 1) ≤ Nat.primeCounting (256 * (M + 1) ^ 2) := by
  let N : ℕ := 256 * (M + 1) ^ 2
  let k : ℝ := 16 * ((M : ℝ) + 1)
  have hN : 4 ≤ N := by
    have hone : 1 ≤ (M + 1)^2 := Nat.one_le_pow _ _ (by omega)
    dsimp [N]
    omega
  have hk : 0 < k := by
    dsimp [k]
    positivity
  have hNk : (N : ℝ) = k ^ 2 := by
    dsimp [N, k]
    push_cast
    ring
  have hlog : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < N by omega)
  have hlogBound : Real.log (N : ℝ) ≤ 2 * k := by
    rw [hNk, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have h := Real.log_le_sub_one_of_pos hk
    linarith
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hpi : (N : ℝ) * Real.log 2 / Real.log (N : ℝ) ≤
      (Nat.primeCounting N : ℝ) := Chebyshev.pi_ge_of_four_le hN
  have hpiMul := (div_le_iff₀ hlog).mp hpi
  have hhalf : k ^ 2 / 2 ≤ (N : ℝ) * Real.log 2 := by
    rw [hNk]
    nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr htwo)]
  have hupper : (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) ≤
      (Nat.primeCounting N : ℝ) * (2 * k) :=
    mul_le_mul_of_nonneg_left hlogBound (Nat.cast_nonneg _)
  have hproduct : k * k ≤ k * (4 * (Nat.primeCounting N : ℝ)) := by
    nlinarith
  have hkBound : k ≤ 4 * (Nat.primeCounting N : ℝ) :=
    le_of_mul_le_mul_left hproduct hk
  have hreal : (4 : ℝ) * ((M : ℝ) + 1) ≤ (Nat.primeCounting N : ℝ) := by
    dsimp [k] at hkBound
    linarith
  exact_mod_cast hreal

/-- Corollary 6.7: a nonempty pool of exactly 4M+3 odd primes can be chosen
 below the explicit quadratic bound. -/
theorem exists_small_prime_pool (M : ℕ) :
    ∃ P : PrimePool, P.primes.card = 4 * M + 3 ∧
      ∀ p ∈ P.primes, p ≤ 256 * (M + 1) ^ 2 := by
  classical
  let N := 256 * (M + 1) ^ 2
  let S := (Nat.primesLE N).erase 2
  have hN : 2 ≤ N := by
    have hone : 1 ≤ (M + 1)^2 := Nat.one_le_pow _ _ (by omega)
    dsimp [N]
    omega
  have htwo : 2 ∈ Nat.primesLE N := Nat.mem_primesLE.mpr ⟨hN, Nat.prime_two⟩
  have hcard : 4 * M + 3 ≤ S.card := by
    simp only [S, Finset.card_erase_of_mem htwo, Nat.primesLE_card_eq_primeCounting]
    have h := prime_supply_quadratic M
    change 4 * (M + 1) ≤ Nat.primeCounting N at h
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨{ primes := T, prime := ?_, three_le := ?_ }, hTc, ?_⟩
  · intro p hp
    exact Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase (hT hp))
  · intro p hp
    have he := hT hp
    have hp2 := (Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase he)).two_le
    have hn := (Finset.mem_erase.mp he).1
    omega
  · intro p hp
    exact Nat.le_of_mem_primesLE (Finset.mem_of_mem_erase (hT hp))

/-- A sharper pool bound, with an explicit bit-length parameter. Taking
`k = floor(log₂(M+1)) + 1` satisfies the hypotheses by elementary powers-of-two
inequalities. The theorem itself uses only the displayed integer hypotheses. -/
theorem prime_supply_quasilinear (M k : ℕ) (hk : 1 ≤ k)
    (hM : M + 1 ≤ 2 ^ k) (hkPow : k ≤ 2 ^ k) :
    8 * (M + 1) ≤ Nat.primeCounting (64 * (M + 1) * k) := by
  let N : ℕ := 64 * (M + 1) * k
  have hN : 4 ≤ N := by
    have hprod := Nat.mul_le_mul (show 1 ≤ M + 1 by omega) hk
    dsimp [N]
    nlinarith
  have hNpow : N ≤ 2 ^ (6 + 2 * k) := by
    calc
      N = 64 * (M + 1) * k := rfl
      _ ≤ 64 * (2 ^ k) * (2 ^ k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 64 hM) hkPow
      _ = 2 ^ (6 + 2 * k) := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  have hlogN : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < N by omega)
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogUpper : Real.log (N : ℝ) ≤
      (6 + 2 * (k : ℝ)) * Real.log 2 := by
    have hpow : (N : ℝ) ≤ (2 : ℝ) ^ (6 + 2 * k) := by exact_mod_cast hNpow
    have h := Real.log_le_log (show (0 : ℝ) < N by exact_mod_cast (show 0 < N by omega)) hpow
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hpi : (N : ℝ) * Real.log 2 / Real.log (N : ℝ) ≤
      (Nat.primeCounting N : ℝ) := Chebyshev.pi_ge_of_four_le hN
  have hpiMul := (div_le_iff₀ hlogN).mp hpi
  have hreal : (N : ℝ) ≤
      (Nat.primeCounting N : ℝ) * (6 + 2 * (k : ℝ)) := by
    apply le_of_mul_le_mul_right _ hlogTwo
    calc
      (N : ℝ) * Real.log 2 ≤
          (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) := hpiMul
      _ ≤ (Nat.primeCounting N : ℝ) *
          ((6 + 2 * (k : ℝ)) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlogUpper (Nat.cast_nonneg _)
      _ = ((Nat.primeCounting N : ℝ) * (6 + 2 * (k : ℝ))) * Real.log 2 := by ring
  have hnat : N ≤ Nat.primeCounting N * (6 + 2 * k) := by exact_mod_cast hreal
  have hsmall : 8 * (M + 1) * (6 + 2 * k) ≤ N := by
    have hscaled := Nat.mul_le_mul_left (48 * (M + 1)) hk
    dsimp [N]
    nlinarith
  exact Nat.le_of_mul_le_mul_right (hsmall.trans hnat) (by omega)

/-- Corollary 6.8: instantiate the explicit parameter by the binary length. -/
theorem prime_supply_bitlength (M : ℕ) :
    8 * (M + 1) ≤ Nat.primeCounting (64 * (M + 1) * Nat.size (M + 1)) := by
  exact prime_supply_quasilinear M (Nat.size (M + 1))
    (Nat.size_pos.mpr (Nat.succ_pos M)) (Nat.lt_size_self _).le
    (Nat.lt_two_pow_self (n := Nat.size (M + 1))).le

/-- Corollary 6.8: an actual O(M log M) bounded pool, including all small cases. -/
theorem exists_fast_prime_pool (M : ℕ) :
    ∃ P : PrimePool, P.primes.card = 4 * M + 3 ∧
      ∀ p ∈ P.primes, p ≤ 64 * (M + 1) * Nat.size (M + 1) := by
  classical
  let N := 64 * (M + 1) * Nat.size (M + 1)
  let S := (Nat.primesLE N).erase 2
  have hk : 1 ≤ Nat.size (M + 1) := Nat.size_pos.mpr (Nat.succ_pos M)
  have hN : 2 ≤ N := by
    have hprod := Nat.mul_le_mul (show 1 ≤ M + 1 by omega) hk
    dsimp [N]
    nlinarith
  have htwo : 2 ∈ Nat.primesLE N := Nat.mem_primesLE.mpr ⟨hN, Nat.prime_two⟩
  have hcard : 4 * M + 3 ≤ S.card := by
    simp only [S, Finset.card_erase_of_mem htwo, Nat.primesLE_card_eq_primeCounting]
    have h := prime_supply_bitlength M
    change 8 * (M + 1) ≤ Nat.primeCounting N at h
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨{ primes := T, prime := ?_, three_le := ?_ }, hTc, ?_⟩
  · intro p hp
    exact Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase (hT hp))
  · intro p hp
    have he := hT hp
    have hp2 := (Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase he)).two_le
    have hn := (Finset.mem_erase.mp he).1
    omega
  · intro p hp
    exact Nat.le_of_mem_primesLE (Finset.mem_of_mem_erase (hT hp))

end MuFingerprint
