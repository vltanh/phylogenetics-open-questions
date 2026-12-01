import HistoryGrowth.Balanced

namespace HistoryGrowth

/-- Cancel the constant in the explicit construction by taking an r-th
power. This lemma uses only integer inequalities. -/
theorem exponent_transfer (n r m k h : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hsize : n ≤ r * (k + 1)) (hlarge : (4 * r) ^ r ≤ n)
    (hh : (k + 1) ^ m ≤ 4 ^ m * h) :
    n ^ ((r - 1) * m) ≤ h ^ r := by
  have hhpow := Nat.pow_le_pow_left hh r
  have he : r * m = m + (r - 1) * m := by
    have her : r - 1 + 1 = r := by omega
    nlinarith
  have hmul : n ^ m * n ^ ((r - 1) * m) ≤ n ^ m * h ^ r := by
    calc
      _ = n ^ (r * m) := by rw [he, pow_add]
      _ ≤ (r * (k + 1)) ^ (r * m) := Nat.pow_le_pow_left hsize _
      _ = r ^ (r * m) * ((k + 1) ^ m) ^ r := by
        rw [mul_pow]
        congr 1
        rw [← pow_mul, Nat.mul_comm m r]
      _ ≤ r ^ (r * m) * (4 ^ m * h) ^ r := Nat.mul_le_mul_left _ hhpow
      _ = ((4 * r) ^ r) ^ m * h ^ r := by
        simp only [mul_pow, ← pow_mul]
        rw [Nat.mul_comm m r]
        ring
      _ ≤ n ^ m * h ^ r :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlarge m)
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos hn _)

/-- A completely finite form of the optimal leading factorial exponent.
It holds at every sufficiently large order, not just a subsequence. -/
theorem uniform_large_exponent (r n : ℕ) (hr : 3 ≤ r) (hn : (4 * r) ^ r ≤ n) :
    ∃ t : Tree, leaves t = n ∧
      n ^ ((r - 2) * (n - 1)) ≤ historyCount t ^ r := by
  have hbase : r ≤ (4 * r) ^ r :=
    (show r ≤ 4 * r by omega).trans
      (le_self_pow (show 1 ≤ 4 * r by omega) (show r ≠ 0 by omega))
  have hnr : r ≤ n := hbase.trans hn
  let k := n / r
  let b := n - k
  have hk : 1 ≤ k := Nat.div_pos hnr (by omega)
  have hkr : k * r ≤ n := Nat.div_mul_le_self n r
  have hklt : k < n := by
    dsimp [k]
    exact Nat.div_lt_self (by omega) (by omega)
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hsum : b + k = n := by dsimp [b]; omega
  have hsize : n ≤ r * (k + 1) := by
    have hmod := Nat.mod_lt n (show 0 < r by omega)
    have hdiv := Nat.div_add_mod n r
    dsimp [k]
    nlinarith
  obtain ⟨t, ht, hlower⟩ := finite_construction b k hb
  have hshort : (k + 1) ^ (b - 1) ≤ 4 ^ (b - 1) * historyCount t := by
    exact (Nat.le_mul_of_pos_left _ hb).trans hlower
  have hpow := exponent_transfer n r (b - 1) k (historyCount t)
    (by omega) (by omega) hsize hn hshort
  have he : (r - 2) * (n - 1) ≤ (r - 1) * (b - 1) := by
    have hn1 : n - 1 + 1 = n := by omega
    have hr1 : r - 1 + 1 = r := by omega
    have hr2 : r - 1 = r - 2 + 1 := by omega
    have hbk : b - 1 + k = n - 1 := by omega
    have hprod : k * r = (r - 1) * k + k := by
      calc
        k * r = k * ((r - 1) + 1) := congrArg (k * ·) hr1.symm
        _ = (r - 1) * k + k := by ring
    have hslack : (r - 1) * k + 1 ≤ n := by omega
    have heq : (r - 1) * (b - 1) + (r - 1) * k + 1 =
        (r - 2) * (n - 1) + n := by
      calc
        _ = (r - 1) * (b - 1 + k) + 1 := by ring
        _ = (r - 1) * (n - 1) + 1 := by rw [hbk]
        _ = _ := by rw [hr2]; nlinarith
    omega
  refine ⟨t, ht.trans hsum, ?_⟩
  exact (pow_le_pow_right' (show 1 ≤ n by omega) he).trans hpow

/-- Uniform upper bound used with `uniform_large_exponent`. The convention
0^0=1 correctly includes the one-taxon tree. -/
theorem uniform_upper (t : Tree) :
    historyCount t ≤ (leaves t - 1) ^ (leaves t - 1) := by
  simpa [leaves_eq_nodes_add_one] using history_upper t

/-- The two sides constitute the finite certificate for leading coefficient
one of log(max H)/(n log n). No analytically unverified hypothesis is used. -/
theorem leading_exponent_certificate :
    (∀ t : Tree, historyCount t ≤ (leaves t - 1) ^ (leaves t - 1)) ∧
    (∀ r n : ℕ, 3 ≤ r → (4 * r) ^ r ≤ n →
      ∃ t : Tree, leaves t = n ∧
        n ^ ((r - 2) * (n - 1)) ≤ historyCount t ^ r) :=
  ⟨uniform_upper, uniform_large_exponent⟩

end HistoryGrowth
