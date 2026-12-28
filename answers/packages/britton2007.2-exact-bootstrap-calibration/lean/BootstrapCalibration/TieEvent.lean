import BootstrapCalibration.Calibration

namespace BootstrapCalibration
noncomputable section
open Finset

theorem bootstrap_binary_formula (p q : ℝ) (n i j k : ℕ) :
    bootstrapRec p q 0 n i j k =
      ∑ a ∈ range (n+1), (n.choose a:ℝ) *
        (p^a*q^(n-a)*vote0 (i+a) (j+(n-a)) k) := by
  induction n generalizing i j k with
  | zero => simp [bootstrapRec]
  | succ n ih =>
    simp only [bootstrapRec,zero_mul,add_zero]
    rw [ih,ih]
    have hsplit := Finset.sum_choose_succ_mul
      (fun a b => p^a*q^b*vote0 (i+a) (j+b) k) n
    rw [show n+1+1=n+2 by omega,hsplit]
    rw [Finset.mul_sum,Finset.mul_sum,add_comm]
    congr 1
    · apply sum_congr rfl
      intro a ha
      have han : a ≤ n := by simpa using (Nat.le_of_lt_succ (mem_range.1 ha))
      have hsub : n+1-a=(n-a)+1 := by omega
      have hj : j+1+(n-a)=j+((n-a)+1) := by omega
      rw [hsub,pow_succ,hj]
      ring
    · apply sum_congr rfl
      intro a ha
      have hi : i+1+a=i+(a+1) := by omega
      rw [pow_succ,hi]
      ring

theorem binomial_normalized (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n+1), binomialWeight n j p = 1 := by
  calc
    (∑ j ∈ range (n+1), binomialWeight n j p) =
        ∑ j ∈ range (n+1), p^j * (1-p)^(n-j) * (n.choose j:ℝ) := by
      apply sum_congr rfl
      intro j hj
      unfold binomialWeight
      ring
    _ = (p+(1-p))^n := (add_pow p (1-p) n).symm
    _ = 1 := by simp

theorem binary_failure_eq_recursion (n : ℕ) (p : ℝ) :
    binaryFailure n p = 1-bootstrapRec p (1-p) 0 n 0 0 0 := by
  rw [bootstrap_binary_formula]
  unfold binaryFailure
  calc
    _ = (∑ j ∈ range (n+1),binomialWeight n j p) -
        ∑ j ∈ range (n+1),(n.choose j:ℝ)*(p^j*(1-p)^(n-j)*vote0 (0+j) (0+(n-j)) 0) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      simp only [Nat.zero_add,binomialWeight]
      ring
    _ = _ := by rw [binomial_normalized]

theorem binary_empirical_failure {i j : ℕ} (hn : 0 < i+j) :
    binaryFailure (i+j) ((i:ℝ)/(i+j)) = 1-informativeBootstrap i j 0 := by
  have hnR : (i:ℝ)+j ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [binary_failure_eq_recursion]
  simp only [informativeBootstrap,Nat.cast_zero,add_zero,zero_div]
  have hq : 1-(i:ℝ)/(i+j) = (j:ℝ)/(i+j) := by field_simp; ring
  rw [hq]

theorem binary_failure_bounds {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ binaryFailure n p ∧ binaryFailure n p ≤ 1 := by
  have hw : ∀ j, 0 ≤ binomialWeight n j p := by
    intro j
    unfold binomialWeight
    positivity
  unfold binaryFailure
  constructor
  · apply sum_nonneg
    intro j hj
    exact mul_nonneg (hw j) (by linarith [(vote_bounds j (n-j) 0).2])
  · calc
      _ ≤ ∑ j ∈ range (n+1), binomialWeight n j p := by
        apply sum_le_sum
        intro j _
        exact mul_le_of_le_one_right (hw j) (sub_le_self 1 (vote_bounds j (n-j) 0).1)
      _ = 1 := binomial_normalized n p

theorem central_binomial_lower (n : ℕ) :
    (2:ℝ)^(2*n) ≤ (2*n+1:ℕ) * ((2*n).choose n : ℝ) := by
  have h : (∑ j ∈ range (2*n+1), (2*n).choose j) ≤
      ∑ _j ∈ range (2*n+1), (2*n).choose n := by
    apply sum_le_sum
    intro j hj
    have hc := Nat.choose_le_middle j (2*n)
    have hh : 2*n/2=n := by omega
    simpa [hh] using hc
  rw [Nat.sum_range_choose] at h
  simp only [sum_const, card_range, nsmul_eq_mul] at h
  exact_mod_cast h

theorem tie_event_lower {m : ℕ} (hm : 0 < m) :
    (1/2:ℝ) * ((6*m).choose (3*m):ℝ) * (2/9:ℝ)^(3*m) ≤
      binaryFailure (6*m) (2/3) := by
  have hterm : ∀ j ∈ range (6*m+1),
      0 ≤ binomialWeight (6*m) j (2/3) * (1-vote0 j (6*m-j) 0) := by
    intro j hj
    have hv := (vote_bounds j (6*m-j) 0).2
    unfold binomialWeight
    have : (0:ℝ) ≤ (1-(2:ℝ)/3) := by norm_num
    positivity
  have he := single_le_sum hterm (show 3*m ∈ range (6*m+1) by simp; omega)
  have hn : 6*m-3*m=3*m := by omega
  have hpos : 0 < 3*m := by omega
  have hvote : vote0 (3*m) (3*m) 0 = 1/2 := by
    have hz : 0 ≠ 3*m := ne_of_lt hpos
    norm_num [vote0,hz]
  change _ ≤ ∑ j ∈ range (6*m+1), _
  rw [hn,hvote] at he
  have hid : binomialWeight (6*m) (3*m) (2/3) * (1-1/2) =
      (1/2:ℝ)*((6*m).choose (3*m):ℝ)*(2/9:ℝ)^(3*m) := by
    unfold binomialWeight
    rw [hn]
    have hthird : (1-(2:ℝ)/3) = 1/3 := by norm_num
    have hhalf : (1-(1:ℝ)/2) = 1/2 := by norm_num
    rw [hthird,hhalf]
    calc
      ((6*m).choose (3*m):ℝ)*(2/3:ℝ)^(3*m)*(1/3:ℝ)^(3*m)*(1/2) =
          (1/2:ℝ)*((6*m).choose (3*m):ℝ)*
            ((2/3:ℝ)^(3*m)*(1/3:ℝ)^(3*m)) := by ring
      _ = (1/2:ℝ)*((6*m).choose (3*m):ℝ)*(2/9:ℝ)^(3*m) := by
        rw [← mul_pow]
        norm_num
  rw [hid] at he
  exact he

theorem tie_polynomial_lower {m : ℕ} (hm : 0 < m) :
    (8/9:ℝ)^(3*m) / (2*(6*m+1:ℕ)) ≤ binaryFailure (6*m) (2/3) := by
  have hc := central_binomial_lower (3*m)
  have h6 : 2*(3*m)=6*m := by omega
  rw [h6] at hc
  have hp : 0 ≤ (2/9:ℝ)^(3*m) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hc hp
  have hid : (2:ℝ)^(6*m)*(2/9:ℝ)^(3*m) = (8/9:ℝ)^(3*m) := by
    have h : 6*m=2*(3*m) := by omega
    rw [h,pow_mul,← mul_pow]
    norm_num
  rw [hid] at hmul
  have hd : 0 < (2*(6*m+1:ℕ):ℝ) := by positivity
  have hb : (8/9:ℝ)^(3*m)/(2*(6*m+1:ℕ)) ≤
      (1/2:ℝ)*((6*m).choose (3*m):ℝ)*(2/9:ℝ)^(3*m) := by
    apply (div_le_iff₀ hd).2
    push_cast at hmul ⊢
    nlinarith
  exact hb.trans (tie_event_lower hm)

/-- A stronger exponential discrepancy, requiring only r^2*(8/9)^3 > 1. -/
theorem sharp_exponential_failure {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    (r^2*(8/9:ℝ)^3)^m * (1-relativeProfile r (4*m) (2*m) 0) ≤
      4*(6*m+1:ℕ)*binaryFailure (6*m) (2/3) := by
  have hp := (exponential_profile_bound hr (2*m)).2
  have hm2 : 2*(2*m)=4*m := by omega
  rw [hm2] at hp
  have hf := tie_polynomial_lower hm
  have hcoef : 0 ≤ (r^2*(8/9:ℝ)^3)^m := by positivity
  have hprod := mul_le_mul_of_nonneg_left hp hcoef
  have hid : (r^2*(8/9:ℝ)^3)^m * (2/r^(2*m)) = 2*(8/9:ℝ)^(3*m) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    field_simp
    <;> ring
  rw [hid] at hprod
  have hden : 0 < (2*(6*m+1:ℕ):ℝ) := by positivity
  have hbound := (div_le_iff₀ hden).1 hf
  push_cast at hbound ⊢
  nlinarith

theorem sharp_exponential_bootstrap {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    (r^2*(8/9:ℝ)^3)^m * (1-relativeProfile r (4*m) (2*m) 0) ≤
      4*(6*m+1:ℕ)*(1-informativeBootstrap (4*m) (2*m) 0) := by
  have h := sharp_exponential_failure hr hm
  have he := binary_empirical_failure (i:=4*m) (j:=2*m) (by omega)
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hn : 4*m+2*m=6*m := by omega
  have hp : (4*(m:ℝ))/(4*(m:ℝ)+2*(m:ℝ)) = 2/3 := by
    field_simp
    <;> ring
  rw [hn] at he
  push_cast at he
  rw [hp] at he
  rw [he] at h
  exact h

end
end BootstrapCalibration
