module

/- Adapted from the companion symmetric split toll formalization, PR #616
   (Apache-2.0), preserving the original finite probability model. -/

public import I2Moments.PDA
public import I2Moments.Yule
import all I2Moments.Defs

public noncomputable section
namespace I2Moments
open scoped BigOperators Nat

private theorem phi_odd (r : ℕ) : phi (r+1) = (2*r-1)‼ := by
  cases r with
  | zero => decide
  | succ r =>
    rw [show 2*(r+1)-1=2*r+1 by omega, Nat.doubleFactorial_eq_prod_odd]
    unfold phi
    rw [Nat.add_sub_cancel, Finset.prod_range_succ']
    simp

private theorem phi_factorial (r : ℕ) : 2^r * phi (r+1) = (r+1).factorial * catalan r := by
  by_cases hz : r=0
  · subst r
    simp [phi, catalan_zero]
  · have hn : 2*r-1+1=2*r := by omega
    have hd := Nat.factorial_eq_mul_doubleFactorial (2*r-1)
    rw [hn, Nat.doubleFactorial_two_mul, ← phi_odd] at hd
    have hc := Nat.choose_mul_factorial_mul_factorial (show r≤2*r by omega)
    rw [show 2*r-r=r by omega, ← show (r+1)*catalan r = (2*r).choose r by
      exact succ_mul_catalan_eq_centralBinom r] at hc
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos r)
    calc
      _ = (2*r).factorial := by rw [hd]; ring
      _ = _ := by rw [← hc, Nat.factorial_succ]; ring

private theorem phi_formula (n : ℕ) (hn : 1 ≤ n) :
    (phi n : ℝ) = (n.factorial : ℝ) * catalan (n-1) / 2^(n-1) := by
  have h := phi_factorial (n-1)
  rw [show n-1+1=n by omega] at h
  have hc := congrArg (fun i : ℕ => (i : ℝ)) h
  push_cast at hc
  apply (eq_div_iff (by positivity : (2 : ℝ)^(n-1) ≠ 0)).mpr
  rwa [mul_comm]

theorem pda_expected_closed (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    expectedClades .uniform n k = clades .uniform n k := by
  rw [pda_expected_graft n k hk hkn, clades,
    phi_formula k (by omega), phi_formula (n-k+1) (by omega), phi_formula n (by omega)]
  simp only [Nat.add_sub_cancel, Nat.factorial_succ (n-k), Nat.cast_mul]
  have hcat' : 0 < catalan (n-1) := by
    have hp := total_pos .uniform (show 0<n by omega)
    have ht := uniform_total (n-1)
    rw [show n-1+1=n by omega] at ht
    rwa [ht] at hp
  have hcat : (catalan (n-1) : ℝ) ≠ 0 := by exact_mod_cast hcat'.ne'
  have hp : (2 : ℝ)^(n-1) = 2^(k-1)*2^(n-k) := by
    rw [← pow_add]
    congr 1
    omega
  have hm' := Nat.choose_mul_factorial_mul_factorial hkn
  have hm := congrArg (fun i : ℕ => (i : ℝ)) hm'
  push_cast at hm
  have hchoose : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  rw [hp, ← hm]
  field_simp [hchoose]
  <;> ring

theorem expected_closed (M : Model) (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    expectedClades M n k = clades M n k := by
  cases M
  · exact pda_expected_closed n k hk hkn
  · exact yule_expected_closed n k hk hkn

private theorem phi_step (m : ℕ) (hm : 1 ≤ m) : phi (m+1) = phi m * (2*m-1) := by
  unfold phi
  rw [Nat.add_sub_cancel, ← show m-1+1=m by omega, Finset.prod_range_succ]
  congr 1

private theorem choose_four_prod (m : ℕ) :
    ((m+4).choose 4 : ℝ) = ((m+4 : ℕ) : ℝ) * (m+3 : ℕ) * (m+2 : ℕ) * (m+1 : ℕ)/24 := by
  have hle : 4 ≤ m + 4 := by omega
  have h := Nat.choose_mul_factorial_mul_factorial hle
  have he : (m+4).factorial = (m+4)*(m+3)*(m+2)*(m+1)*m.factorial := by
    rw [Nat.factorial_succ (m+3), Nat.factorial_succ (m+2), Nat.factorial_succ (m+1),
      Nat.factorial_succ m]
    ring
  rw [show m+4-4=m by omega, show (4 : ℕ).factorial=24 by decide, he] at h
  have h' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) h
  have hc := congrArg (fun i : ℕ => (i : ℝ)) h'
  push_cast at hc
  push_cast
  apply (eq_div_iff (by norm_num : (24 : ℝ) ≠ 0)).mpr
  simpa [Nat.cast_add, Nat.cast_ofNat, mul_comm] using hc

private theorem pda_four_lower (n : ℕ) (hn : 4 ≤ n) :
    5*(n : ℝ)/64 ≤ clades .uniform n 4 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
  have hrec : phi (m+4) = phi (m+1)*(2*m+1)*(2*m+3)*(2*m+5) := by
    have h1 := phi_step (m+1) (by omega)
    have h2 := phi_step (m+2) (by omega)
    have h3 := phi_step (m+3) (by omega)
    rw [show 2*(m+1)-1=2*m+1 by omega] at h1
    rw [show 2*(m+2)-1=2*m+3 by omega] at h2
    rw [show 2*(m+3)-1=2*m+5 by omega] at h3
    rw [h3,h2,h1]
  have hphi : (phi (m+1) : ℝ) ≠ 0 := by
    have hpos : 0 < phi (m+1) := by rw [phi_odd]; exact Nat.doubleFactorial_pos _
    exact_mod_cast hpos.ne'
  have hx : 1/2 ≤ ((m+1 : ℕ) : ℝ)/(2*(m : ℝ)+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    push_cast
    linarith
  have hy : 1/2 ≤ ((m+2 : ℕ) : ℝ)/(2*(m : ℝ)+3) := by
    apply (le_div_iff₀ (by positivity)).mpr
    push_cast
    linarith
  have hz : 1/2 ≤ ((m+3 : ℕ) : ℝ)/(2*(m : ℝ)+5) := by
    apply (le_div_iff₀ (by positivity)).mpr
    push_cast
    linarith
  have he : clades .uniform (m+4) 4 = 15/24 * ((m+4 : ℕ) : ℝ) *
      (((m+1 : ℕ) : ℝ)/(2*(m : ℝ)+1)) * (((m+2 : ℕ) : ℝ)/(2*(m : ℝ)+3)) *
      (((m+3 : ℕ) : ℝ)/(2*(m : ℝ)+5)) := by
    rw [clades, show m+4-4+1=m+1 by omega, hrec, choose_four_prod, show phi 4=15 by decide]
    push_cast
    field_simp
    <;> ring
  rw [he]
  calc
    _ = (15/24 : ℝ) * (↑(m+4) : ℝ) * (1/2) * (1/2) * (1/2) := by ring
    _ ≤ _ := by
      have h0 : 0 ≤ (15/24 : ℝ)*(↑(m+4) : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hx h0
      have h2 := mul_le_mul h1 hy (by norm_num) (by positivity)
      exact mul_le_mul h2 hz (by norm_num) (by positivity)

theorem pda_linear_bound (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0)
    (n : ℕ) (hn : 4 ≤ n) : (n : ℝ)*(t 1 2+t 1 3)^2/80 ≤ additiveVariance .uniform t n := by
  apply linear_bound_of_clade_count .uniform t hs hz n hn
  rw [pda_expected_closed n 4 (by decide) hn]
  exact pda_four_lower n hn

end I2Moments
