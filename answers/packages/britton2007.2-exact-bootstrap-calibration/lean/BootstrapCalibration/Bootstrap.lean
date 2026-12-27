import BootstrapCalibration.Defs

namespace BootstrapCalibration
noncomputable section

theorem vote_bounds (i j k : ℕ) : 0 ≤ vote0 i j k ∧ vote0 i j k ≤ 1 := by
  unfold vote0
  split_ifs <;> norm_num

theorem vote_unanimous {n : ℕ} (hn : 0 < n) : vote0 n 0 0 = 1 := by
  have hn0 : 0 ≠ n := ne_of_lt hn
  simp [vote0, hn0]

theorem vote_other_unanimous {n : ℕ} (hn : 0 < n) : vote0 0 n 0 = 0 := by
  have hn0 : ¬ n ≤ 0 := by omega
  simp [vote0, hn0]

theorem bootstrap_bounds {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ s) (hsum : p+q+s=1) (n i j k : ℕ) :
    0 ≤ bootstrapRec p q s n i j k ∧ bootstrapRec p q s n i j k ≤ 1 := by
  induction n generalizing i j k with
  | zero => exact vote_bounds i j k
  | succ n ih =>
    dsimp only [bootstrapRec]
    have h0 := ih (i+1) j k
    have h1 := ih i (j+1) k
    have h2 := ih i j (k+1)
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg hp h0.1) (mul_nonneg hq h1.1)) (mul_nonneg hs h2.1)
    · have h0' := mul_le_mul_of_nonneg_left h0.2 hp
      have h1' := mul_le_mul_of_nonneg_left h1.2 hq
      have h2' := mul_le_mul_of_nonneg_left h2.2 hs
      nlinarith

theorem bootstrap_unanimous_rec (n i j k : ℕ) :
    bootstrapRec 1 0 0 n i j k = vote0 (i+n) j k := by
  induction n generalizing i with
  | zero => simp [bootstrapRec]
  | succ n ih =>
    simp only [bootstrapRec, one_mul, zero_mul, add_zero]
    rw [ih]
    congr 1
    omega

theorem unanimous_bootstrap {n : ℕ} (hn : 0 < n) :
    informativeBootstrap n 0 0 = 1 := by
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [informativeBootstrap, Nat.cast_zero, add_zero, zero_div, div_self hnR]
  rw [bootstrap_unanimous_rec]
  simpa using vote_unanimous hn

/-- A specific event: all remaining draws choose split class 1. -/
theorem bootstrap_failure_event {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ s) (hsum : p+q+s=1) (n i j k : ℕ) :
    q^n * (1-vote0 i (j+n) k) ≤ 1-bootstrapRec p q s n i j k := by
  induction n generalizing i j k with
  | zero => simp [bootstrapRec]
  | succ n ih =>
    have h0 := (bootstrap_bounds hp hq hs hsum n (i+1) j k).2
    have h2 := (bootstrap_bounds hp hq hs hsum n i j (k+1)).2
    have h1 := mul_le_mul_of_nonneg_left (ih i (j+1) k) hq
    have hnon0 : 0 ≤ p*(1-bootstrapRec p q s n (i+1) j k) := by positivity
    have hnon2 : 0 ≤ s*(1-bootstrapRec p q s n i j (k+1)) := by positivity
    have hindex : j+(n+1)=(j+1)+n := by omega
    rw [hindex, pow_succ]
    dsimp only [bootstrapRec]
    nlinarith

theorem two_thirds_event {m : ℕ} (hm : 0 < m) :
    (1/27:ℝ)^m ≤ 1-twoThirdsBootstrap m := by
  have hn : 0 < 3*m := by omega
  have he := bootstrap_failure_event (p:=2/3) (q:=1/3) (s:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (3*m) 0 0 0
  rw [Nat.zero_add, vote_other_unanimous hn] at he
  simp only [sub_zero, mul_one] at he
  have hp : (1/3:ℝ)^(3*m) = (1/27:ℝ)^m := by
    rw [pow_mul]
    norm_num
  rw [hp] at he
  exact he

theorem two_thirds_is_empirical {m : ℕ} (hm : 0 < m) :
    informativeBootstrap (2*m) m 0 = twoThirdsBootstrap m := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  unfold informativeBootstrap twoThirdsBootstrap
  have hn : 2*m+m+0=3*m := by omega
  rw [hn]
  congr 1 <;> push_cast <;> field_simp <;> ring

end
end BootstrapCalibration
