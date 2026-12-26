import BootstrapCalibration.Model
import BootstrapCalibration.Bootstrap

namespace BootstrapCalibration
noncomputable section

theorem power_at_least_one {r : ℝ} (hr : 1 ≤ r) (n : ℕ) : 1 ≤ r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    nlinarith

theorem power_mono {r : ℝ} (hr : 1 ≤ r) {i j : ℕ} (hij : i ≤ j) :
    r^i ≤ r^j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  have h0 : 0 ≤ r^i := pow_nonneg (by linarith) _
  have h1 := power_at_least_one hr d
  nlinarith

theorem power_strict {r : ℝ} (hr : 1 < r) {i j : ℕ} (hij : i < j) :
    r^i < r^j := by
  have hle : i+1 ≤ j := by omega
  have hp := power_mono (le_of_lt hr) hle
  have hpos : 0 < r^i := pow_pos (by linarith) _
  rw [pow_succ] at hp
  nlinarith

theorem selected_profile_bounds {r : ℝ} (hr : 1 ≤ r) (i j k : ℕ)
    (hj : j ≤ i) (hk : k ≤ i) :
    (1/3:ℝ) ≤ relativeProfile r i j k ∧ relativeProfile r i j k ≤ 1 := by
  have h0 : 0 < r^i := pow_pos (by linarith) _
  have h1 : 0 < r^j := pow_pos (by linarith) _
  have h2 : 0 < r^k := pow_pos (by linarith) _
  have hji := power_mono hr hj
  have hki := power_mono hr hk
  have hd : 0 < r^i+r^j+r^k := by positivity
  unfold relativeProfile
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith
  · apply (div_le_iff₀ hd).2
    linarith

theorem one_sided_gap_upper {r p q s : ℝ} (hr : 1 ≤ r)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) (hsum : p+q+s=1)
    (n i j k : ℕ) (hj : j ≤ i) (hk : k ≤ i) :
    bootstrapRec p q s n 0 0 0 - relativeProfile r i j k ≤ 2/3 := by
  have hB := (bootstrap_bounds hp hq hs hsum n 0 0 0).2
  have hP := (selected_profile_bounds hr i j k hj hk).1
  linarith

theorem unanimous_gap {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    informativeBootstrap n 0 0 - relativeProfile r n 0 0 = 2/(r^n+2) := by
  rw [unanimous_bootstrap hn]
  simp only [relativeProfile, pow_zero]
  have hd : r^n+1+1 ≠ 0 := by positivity
  field_simp
  ring

/-- A rational finite-length bound, used instead of an unformalized limit. -/
theorem geometric_power_bound {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (hn : (n:ℝ)*x < 1) : (1+x)^n * (1-(n:ℝ)*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : (n:ℝ)*x < 1 := by push_cast at hn; nlinarith
    have hi := ih hn'
    have hpow : 0 ≤ (1+x)^n := by positivity
    have hs : (1+x)*(1-((n:ℝ)+1)*x) ≤ 1-(n:ℝ)*x := by
      have : 0 ≤ ((n:ℝ)+1)*x^2 := by positivity
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hs hpow
    rw [pow_succ]
    push_cast
    nlinarith

theorem long_unanimous_gap {n : ℕ} (hn : 0 < n) {K : ℝ} (hK : 1 < K) :
    2*(K-1)/(3*K-2) ≤
      informativeBootstrap n 0 0 - relativeProfile (1+1/(K*n)) n 0 0 := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hK0 : 0 < K := by linarith
  have hden : 0 < K*(n:ℝ) := mul_pos hK0 hnR
  have hx : 0 ≤ 1/(K*(n:ℝ)) := by positivity
  have hncalc : (n:ℝ)*(1/(K*(n:ℝ))) = 1/K := by field_simp; ring
  have hsmall : (n:ℝ)*(1/(K*(n:ℝ))) < 1 := by
    rw [hncalc]
    exact (div_lt_iff₀ hK0).2 (by linarith)
  have hp := geometric_power_bound hx n hsmall
  rw [hncalc] at hp
  have hpow : 0 < (1+1/(K*(n:ℝ)))^n := by positivity
  have hA : (1+1/(K*(n:ℝ)))^n * (K-1) ≤ K := by
    have hh := mul_le_mul_of_nonneg_right hp (le_of_lt hK0)
    have hid : (1-1/K)*K=K-1 := by field_simp; ring
    calc
      (1+1/(K*(n:ℝ)))^n * (K-1) =
          ((1+1/(K*(n:ℝ)))^n * (1-1/K))*K := by rw [← hid]; ring
      _ ≤ 1*K := hh
      _ = K := by ring
  rw [unanimous_gap (by positivity) hn]
  have hd0 : 0 < 3*K-2 := by linarith
  have hd1 : 0 < (1+1/(K*(n:ℝ)))^n+2 := by positivity
  apply (div_le_div_iff₀ hd0 hd1).2
  nlinarith

theorem sharp_gap_arbitrary_length {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 < K ∧
      2/3-ε < informativeBootstrap n 0 0 - relativeProfile (1+1/(K*n)) n 0 0 := by
  let K : ℝ := 2+1/ε
  have hinv : 0 < 1/ε := by positivity
  have hK : 1 < K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  have hb := long_unanimous_gap hn hK
  have hd : 0 < 3*K-2 := by linarith
  have he : ε*(1/ε)=1 := by field_simp
  have hnear : 2/3-ε < 2*(K-1)/(3*K-2) := by
    apply (lt_div_iff₀ hd).2
    dsimp [K]
    nlinarith
  exact hnear.trans_le hb

theorem exponential_profile_bound {r : ℝ} (hr : 0 < r) (m : ℕ) :
    0 < 1-relativeProfile r (2*m) m 0 ∧
      1-relativeProfile r (2*m) m 0 ≤ 2/r^m := by
  have hm : 0 < r^m := pow_pos hr _
  have heq : r^(2*m) = (r^m)^2 := by rw [mul_comm 2 m, pow_mul]
  unfold relativeProfile
  rw [heq, pow_zero]
  have hd : 0 < (r^m)^2+r^m+1 := by positivity
  have hf : 1-(r^m)^2/((r^m)^2+r^m+1) =
      (r^m+1)/((r^m)^2+r^m+1) := by field_simp; ring
  rw [hf]
  constructor
  · positivity
  · apply (div_le_div_iff₀ hd hm).2
    nlinarith

theorem exponential_failure_separation {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hm : 0 < m) :
    (r/27)^m * (1-relativeProfile r (2*m) m 0) ≤
      2*(1-twoThirdsBootstrap m) := by
  have he := two_thirds_event hm
  have hp := (exponential_profile_bound hr m).2
  have hc : 0 ≤ (r/27)^m := by positivity
  have hh := mul_le_mul_of_nonneg_left hp hc
  have hid : (r/27)^m * (2/r^m) = 2*(1/27:ℝ)^m := by
    rw [div_pow]
    field_simp
    <;> ring
  rw [hid] at hh
  linarith

end
end BootstrapCalibration
