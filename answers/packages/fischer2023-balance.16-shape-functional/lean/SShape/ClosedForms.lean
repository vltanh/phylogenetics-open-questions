module

public import SShape.PDA
public import SShape.Yule
import all SShape.Defs

public noncomputable section
namespace SShape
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
    expectedClades .uniform n k = clade .uniform n k := by
  rw [pda_expected_graft n k hk hkn, clade,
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
    expectedClades M n k = clade M n k := by
  cases M
  · exact pda_expected_closed n k hk hkn
  · exact yule_expected_closed n k hk hkn

end SShape
