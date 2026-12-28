import MedianBarrier.Optima

namespace MedianBarrier

theorem triple_pool_value (n : ℕ) (hn : 8 ≤ n) :
    poolCost n 3 n = 2 * (n - 1) ^ 2 := by
  have hnZ : (8 : ℤ) ≤ n := by exact_mod_cast hn
  have hl := leaf_cost_int n n (by omega) (by omega)
  have hd := decoy_cost_int n 3 n (by omega) (by omega)
  norm_num at hd
  have h : (leafCost n n : ℤ) ≤ (decoyCost n 3 n : ℤ) := by
    nlinarith only [hnZ, hl, hd]
  have hnat : leafCost n n ≤ decoyCost n 3 n := by exact_mod_cast h
  rw [poolCost, min_eq_left hnat]
  unfold leafCost
  ring

lemma witness_parameters {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) :
    2 * p + 2 ≤ witnessSize p q ∧ 3 ≤ witnessSize p q ∧
    (q : ℤ) * ((p : ℤ) + 4) < (witnessSize p q : ℤ) := by
  have hpq : p ≤ p * q := by simpa using Nat.mul_le_mul_left p hq
  constructor
  · unfold witnessSize
    nlinarith
  constructor
  · unfold witnessSize
    nlinarith
  · have hpZ : 0 ≤ (p : ℤ) := by positivity
    simp only [witnessSize, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    nlinarith only [hpZ]

lemma witness_cost_gap {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) :
    let n := witnessSize p q
    (2 * (q : ℤ) - 1) * (n : ℤ) ^ 2 < (q : ℤ) * (leafCost n n : ℤ) ∧
    (2 * (q : ℤ) - 1) * (n : ℤ) ^ 2 < (q : ℤ) * (decoyCost n p n : ℤ) := by
  dsimp only
  let n := witnessSize p q
  have hparams := witness_parameters hp hq
  have hn : 2 * p + 2 ≤ n := hparams.1
  have hn₃ : 3 ≤ n := hparams.2.1
  have hqZ : 0 ≤ (q : ℤ) := by positivity
  have hpZ : 0 ≤ (p : ℤ) := by positivity
  have hnZ : 0 < (n : ℤ) := by exact_mod_cast (show 0 < n by omega)
  have hdef : (q : ℤ) * ((p : ℤ) + 4) * n < (n : ℤ) ^ 2 := by
    have h := mul_lt_mul_of_pos_right hparams.2.2 hnZ
    nlinarith
  have hprod : 0 ≤ (q : ℤ) * p * n :=
    mul_nonneg (mul_nonneg hqZ hpZ) hnZ.le
  have hpn : (p : ℤ) ≤ n := by exact_mod_cast (show p ≤ n by omega)
  have hrest : 0 ≤ (q : ℤ) * (4 * (n : ℤ) - p) :=
    mul_nonneg hqZ (by omega)
  constructor
  · change (2 * (q : ℤ) - 1) * (n : ℤ) ^ 2 < (q : ℤ) * (leafCost n n : ℤ)
    rw [leaf_cost_int n n (by omega) (by omega)]
    nlinarith
  · change (2 * (q : ℤ) - 1) * (n : ℤ) ^ 2 < (q : ℤ) * (decoyCost n p n : ℤ)
    rw [decoy_cost_int n p n (by omega) (by omega)]
    nlinarith

/- An explicit finite witness for every proposed rational factor 2-1/q.
   Together with the unique-optimum theorem, the denominator is the true OPT. -/
theorem no_factor_below_two (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (w : List (Letter (witnessSize p q) p))
    (hw : IsCandidate (witnessSize p q) w) :
    (2 * (q : ℤ) - 1) * (witnessSize p q : ℤ) ^ 2 <
      (q : ℤ) * (starCost (witnessSize p q) w : ℤ) := by
  let n := witnessSize p q
  have hparams := witness_parameters hp hq
  have hn : p ≤ n := by dsimp [n]; omega
  obtain ⟨x, hx, rfl⟩ :=
    (candidate_characterization n hparams.2.1 hp hn w).mp hw
  have hgap := witness_cost_gap hp hq
  cases x with
  | hub => exact False.elim (hx rfl)
  | leaf i => rw [star_leaf_cost]; exact hgap.1
  | decoy S => rw [star_decoy_cost]; exact hgap.2

end MedianBarrier
