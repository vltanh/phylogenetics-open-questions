module

public import CollessWeights.Defs

@[expose] public section
namespace CollessWeights

theorem tower_power (p m d : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    (tower p m d)^(m^d) = (p : ℝ) := by
  have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpow : ((m:ℝ)^d) ≠ 0 := pow_ne_zero _ hmp.ne'
  unfold tower
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_pow]
  rw [one_div, inv_mul_cancel₀ hpow, Real.rpow_one]

theorem tower_bounds (p m d : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    1 < tower p m d ∧ tower p m d ≤ (p : ℝ) := by
  have hmp : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm1 : (1:ℝ) ≤ (m:ℝ)^d := one_le_pow₀ hmp
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold tower
  refine ⟨Real.one_lt_rpow hp1 (by positivity), ?_⟩
  calc
    _ ≤ (p:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le
      ((div_le_iff₀ (show (0:ℝ)<(m:ℝ)^d by positivity)).2 (by simpa using hm1))
    _ = _ := Real.rpow_one _

theorem tower_growth (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    CombGrowth (tower p m) := by
  intro k hk
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hmp : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm0 : (0:ℝ) < m := by linarith
  have hmono : tower p m k < tower p m (k-1) := by
    unfold tower
    apply Real.rpow_lt_rpow_of_exponent_lt hp1
    apply one_div_lt_one_div_of_lt (by positivity)
    exact pow_lt_pow_right₀ hmp (by omega)
  have hk0 := (tower_bounds p m k hp hm).1
  have h2 := (tower_bounds p m 2 hp hm).1
  constructor <;> linarith

end CollessWeights
