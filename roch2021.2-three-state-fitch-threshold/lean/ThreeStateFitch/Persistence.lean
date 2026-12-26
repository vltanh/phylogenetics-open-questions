import Mathlib

/-! An elementary scalar barrier lemma. No topology or compactness is used.
Source-reviewed draft; compilation has not been run. -/
namespace ThreeStateFitch

/-- A positive multiplicative step bound controls every finite prefix. -/
theorem scalar_power_lower (L : ℕ → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (hstep : ∀ n, m * L n ≤ L (n + 1)) :
    ∀ n, m ^ n * L 0 ≤ L n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        m ^ (n + 1) * L 0 = m * (m ^ n * L 0) := by
          rw [pow_succ]
          ring
        _ ≤ m * L n := mul_le_mul_of_nonneg_left ih hm
        _ ≤ L (n + 1) := hstep n

/-- Once a small signal cannot decrease, jumps from above the small region
are bounded below by the multiplicative step bound. -/
theorem scalar_barrier_bound (L : ℕ → ℝ) (K : ℕ) (m δ c : ℝ)
    (hm : 0 ≤ m) (hc : c ≤ m * δ)
    (hprefix : ∀ n, n ≤ K → c ≤ L n)
    (hstep : ∀ n, m * L n ≤ L (n + 1))
    (hsmall : ∀ n, K ≤ n → L n ≤ δ → L n ≤ L (n + 1)) :
    ∀ n, c ≤ L n := by
  intro n
  induction n with
  | zero => exact hprefix 0 (Nat.zero_le K)
  | succ n ih =>
      by_cases hn : n < K
      · exact hprefix (n + 1) (by omega)
      · have hKn : K ≤ n := by omega
        by_cases hs : L n ≤ δ
        · exact ih.trans (hsmall n hKn hs)
        · have hδn : δ ≤ L n := le_of_lt (lt_of_not_ge hs)
          exact hc.trans ((mul_le_mul_of_nonneg_left hδn hm).trans (hstep n))

/-- Explicit uniform persistence from a finite-time small-signal barrier. -/
theorem scalar_persistence_explicit (L : ℕ → ℝ) (K : ℕ) (m δ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1) (hδ : 0 < δ) (hzero : 0 < L 0)
    (hstep : ∀ n, m * L n ≤ L (n + 1))
    (hsmall : ∀ n, K ≤ n → L n ≤ δ → L n ≤ L (n + 1)) :
    0 < min (m ^ K * L 0) (m * δ) ∧
      ∀ n, min (m ^ K * L 0) (m * δ) ≤ L n := by
  have hfirst : 0 < m ^ K * L 0 := mul_pos (pow_pos hm K) hzero
  have hsecond : 0 < m * δ := mul_pos hm hδ
  constructor
  · exact lt_min hfirst hsecond
  · apply scalar_barrier_bound L K m δ (min (m ^ K * L 0) (m * δ))
      hm.le (min_le_right _ _)
    · intro n hn
      have hpow : m ^ K ≤ m ^ n := pow_le_pow_of_le_one hm.le hm1 hn
      exact (min_le_left _ _).trans
        ((mul_le_mul_of_nonneg_right hpow hzero.le).trans
          (scalar_power_lower L m hm.le hstep n))
    · exact hstep
    · exact hsmall

theorem scalar_persistence (L : ℕ → ℝ) (K : ℕ) (m δ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1) (hδ : 0 < δ) (hzero : 0 < L 0)
    (hstep : ∀ n, m * L n ≤ L (n + 1))
    (hsmall : ∀ n, K ≤ n → L n ≤ δ → L n ≤ L (n + 1)) :
    ∃ c > 0, ∀ n, c ≤ L n := by
  exact ⟨min (m ^ K * L 0) (m * δ),
    scalar_persistence_explicit L K m δ hm hm1 hδ hzero hstep hsmall⟩

end ThreeStateFitch
