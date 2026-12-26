import Mathlib

/-!
# Profiling the Poisson count term

`x` denotes the expected total count on an edge.  An exponential prior of
rate `ρ` on that total mean contributes `exp (-ρ*x)`; its normalizing
constant is common to all three edges and is suppressed.  In the paper's
per-site parameterization, `ρ = λ/n`.

The count and mean profiles are proved below.
-/

namespace HolderMAP

noncomputable section

def profiledPoisson (k : ℕ) : ℝ :=
  Real.exp (-(k : ℝ)) * (k : ℝ)^k / (k.factorial : ℝ)

def countWeight (t : ℝ) (k : ℕ) : ℝ := t^k * profiledPoisson k

def tiltedPoisson (ρ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(1 + ρ) * x) * x^k / (k.factorial : ℝ)

def attenuation (ρ : ℝ) : ℝ := 1 / (1 + ρ)

@[simp] theorem profiledPoisson_zero : profiledPoisson 0 = 1 := by
  norm_num [profiledPoisson]

@[simp] theorem profiledPoisson_one : profiledPoisson 1 = Real.exp (-1) := by
  norm_num [profiledPoisson]

@[simp] theorem profiledPoisson_two :
    profiledPoisson 2 = 2 * Real.exp (-1)^2 := by
  norm_num [profiledPoisson]
  rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
  ring

theorem profiledPoisson_pos (k : ℕ) : 0 < profiledPoisson k := by
  cases k with
  | zero => simp
  | succ k =>
      unfold profiledPoisson
      positivity

theorem profiledPoisson_succ (k : ℕ) (hk : 0 < k) :
    profiledPoisson (k+1) = profiledPoisson k * Real.exp (-1) *
      (((k : ℝ)+1)/(k : ℝ))^k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hs : (k : ℝ)+1 ≠ 0 := by positivity
  unfold profiledPoisson
  simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  rw [show -((k : ℝ)+1) = -(k : ℝ) + -1 by ring, Real.exp_add]
  simp only [pow_succ, div_pow]
  field_simp
  <;> ring

theorem poisson_ratio_le_one (k : ℕ) (hk : 0 < k) :
    Real.exp (-1) * (((k : ℝ)+1)/(k : ℝ))^k ≤ 1 := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hb : ((k : ℝ)+1)/(k : ℝ) ≤ Real.exp (1/(k : ℝ)) := by
    convert Real.add_one_le_exp (1/(k : ℝ)) using 1 <;> field_simp <;> ring
  have hp := pow_le_pow_left₀ (by positivity :
    (0 : ℝ) ≤ ((k : ℝ)+1)/(k : ℝ)) hb k
  rw [← Real.exp_natCast_mul] at hp
  have hi : (k : ℝ) * (1/(k : ℝ)) = 1 := by field_simp
  rw [hi] at hp
  have hm := mul_le_mul_of_nonneg_left hp (le_of_lt (Real.exp_pos (-1)))
  simpa [← Real.exp_add] using hm

theorem profiledPoisson_antitone : Antitone profiledPoisson := by
  apply antitone_nat_of_succ_le
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  · rw [profiledPoisson_succ k hk]
    have h := mul_le_mul_of_nonneg_left (poisson_ratio_le_one k hk)
      (le_of_lt (profiledPoisson_pos k))
    simpa [mul_assoc] using h

theorem countWeight_pos {t : ℝ} (ht : 0 < t) (k : ℕ) :
    0 < countWeight t k := by
  exact mul_pos (pow_pos ht k) (profiledPoisson_pos k)

theorem countWeight_antitone {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Antitone (countWeight t) := by
  apply antitone_nat_of_succ_le
  intro k
  unfold countWeight
  apply mul_le_mul
  · rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg ht0 _) ht1
  · exact profiledPoisson_antitone (Nat.le_succ k)
  · exact le_of_lt (profiledPoisson_pos _)
  · exact pow_nonneg ht0 _

@[simp] theorem countWeight_zero (t : ℝ) : countWeight t 0 = 1 := by
  simp [countWeight]

@[simp] theorem countWeight_one (t : ℝ) : countWeight t 1 = t * Real.exp (-1) := by
  simp [countWeight]

@[simp] theorem countWeight_two (t : ℝ) :
    countWeight t 2 = 2 * t^2 * Real.exp (-1)^2 := by
  simp [countWeight]
  ring

theorem attenuation_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < attenuation ρ := by
  unfold attenuation
  positivity

theorem attenuation_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) : attenuation ρ ≤ 1 := by
  unfold attenuation
  exact (div_le_one (by positivity)).2 (by linarith)

/-- The elementary bound behind the exact mean profile. -/
theorem poisson_power_bound (k : ℕ) (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x) :
    (x/(k : ℝ))^k ≤ Real.exp (x-(k : ℝ)) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have he : x/(k : ℝ) ≤ Real.exp (x/(k : ℝ)-1) := by
    simpa using Real.add_one_le_exp (x/(k : ℝ)-1)
  have hp := pow_le_pow_left₀ (div_nonneg hx hkR.le) he k
  rw [← Real.exp_natCast_mul] at hp
  convert hp using 1
  congr 1
  field_simp <;> ring

theorem poisson_power_strict (k : ℕ) (hk : 0 < k) (x : ℝ)
    (hx : 0 ≤ x) (hne : x ≠ (k : ℝ)) :
    (x/(k : ℝ))^k < Real.exp (x-(k : ℝ)) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hz : x/(k : ℝ)-1 ≠ 0 := by
    intro h
    apply hne
    exact (div_eq_one_iff_eq hk0).mp (by linarith)
  have he : x/(k : ℝ) < Real.exp (x/(k : ℝ)-1) := by
    simpa using Real.add_one_lt_exp hz
  have hp := pow_lt_pow_left₀ he (div_nonneg hx hkR.le) (Nat.ne_of_gt hk)
  rw [← Real.exp_natCast_mul] at hp
  convert hp using 1
  congr 1
  field_simp <;> ring

theorem poisson_factorization (k : ℕ) (hk : 0 < k) (x : ℝ) :
    tiltedPoisson 0 k x =
      (Real.exp (-x) * (k : ℝ)^k / (k.factorial : ℝ)) * (x/(k : ℝ))^k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [tiltedPoisson, add_zero, neg_one_mul, div_pow]
  field_simp <;> ring

theorem profile_factorization (k : ℕ) (x : ℝ) :
    profiledPoisson k =
      (Real.exp (-x) * (k : ℝ)^k / (k.factorial : ℝ)) * Real.exp (x-(k : ℝ)) := by
  have he : Real.exp (-x) * Real.exp (x-(k : ℝ)) = Real.exp (-(k : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold profiledPoisson
  calc
    Real.exp (-(k : ℝ)) * (k : ℝ)^k / (k.factorial : ℝ) =
        (Real.exp (-x) * Real.exp (x-(k : ℝ))) * (k : ℝ)^k /
          (k.factorial : ℝ) := by rw [he]
    _ = _ := by ring

theorem poisson_profile_le (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    tiltedPoisson 0 k x ≤ profiledPoisson k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [tiltedPoisson, profiledPoisson_zero, Nat.cast_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one, add_zero, neg_one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · rw [poisson_factorization k hk x, profile_factorization k x]
    exact mul_le_mul_of_nonneg_left (poisson_power_bound k hk x hx) (by positivity)

theorem poisson_profile_strict (k : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hne : x ≠ (k : ℝ)) : tiltedPoisson 0 k x < profiledPoisson k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm (by simpa using hne))
    simp only [tiltedPoisson, profiledPoisson_zero, Nat.cast_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one, add_zero, neg_one_mul]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  · have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    rw [poisson_factorization k hk x, profile_factorization k x]
    exact mul_lt_mul_of_pos_left (poisson_power_strict k hk x hx hne) (by positivity)

theorem tiltedPoisson_rescale (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) (x : ℝ) :
    tiltedPoisson ρ k x = attenuation ρ ^ k * tiltedPoisson 0 k ((1+ρ)*x) := by
  have hρ0 : 1+ρ ≠ 0 := by positivity
  simp only [tiltedPoisson, attenuation, add_zero, neg_one_mul, mul_pow, div_pow]
  field_simp <;> ring

theorem tilted_profile_le (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    tiltedPoisson ρ k x ≤ countWeight (attenuation ρ) k := by
  rw [tiltedPoisson_rescale ρ hρ]
  exact mul_le_mul_of_nonneg_left (poisson_profile_le k ((1+ρ)*x) (by positivity))
    (pow_nonneg (attenuation_pos hρ).le _)

theorem tilted_profile_at_mean (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) :
    tiltedPoisson ρ k ((k : ℝ)/(1+ρ)) = countWeight (attenuation ρ) k := by
  have hρ0 : 1+ρ ≠ 0 := by positivity
  unfold tiltedPoisson countWeight attenuation profiledPoisson
  have he : -(1+ρ)*((k : ℝ)/(1+ρ)) = -(k : ℝ) := by field_simp <;> ring
  rw [he]
  simp only [div_pow, one_pow]
  ring

theorem tilted_profile_eq_iff (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    tiltedPoisson ρ k x = countWeight (attenuation ρ) k ↔ x=(k : ℝ)/(1+ρ) := by
  constructor
  · intro h
    by_contra hne
    have hne' : (1+ρ)*x ≠ (k : ℝ) := by
      intro hh
      apply hne
      apply (eq_div_iff (by positivity : 1+ρ ≠ 0)).2
      simpa [mul_comm] using hh
    have hs := mul_lt_mul_of_pos_left
      (poisson_profile_strict k ((1+ρ)*x) (by positivity) hne')
      (pow_pos (attenuation_pos hρ) k)
    rw [← tiltedPoisson_rescale ρ hρ] at hs
    exact (ne_of_lt hs) h
  · rintro rfl
    exact tilted_profile_at_mean ρ hρ k

end

end HolderMAP
