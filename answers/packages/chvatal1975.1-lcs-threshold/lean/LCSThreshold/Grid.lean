module
public import LCSThreshold.Move
public import LCSThreshold.Fold
public import LCSThreshold.Repeat
public import LCSThreshold.Limit
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical

theorem grid_bound (n k : ℕ) (s : ℝ) (hs : 0 < s) :
    s * (2 * avg (diagonal (n := n)) - expectedLcs n - 2*k) ≤
      Real.log (((n/(2*k+1) : ℕ):ℝ)+1) + n*s^2/4 := by
  let f (p : WordPair n) := s*(2*diagonal p - (lcs p.1 p.2 : ℝ) - 2*k)
  have eq : avg f = s * (2 * avg (diagonal (n := n)) - expectedLcs n - 2*k) := by
    unfold f avg expectedLcs
    have nz : (Fintype.card (WordPair n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  have estimate (i : Fin (n+1)) :
      avg (fun p => Real.exp (s * diff i p)) ≤ Real.exp (n*s^2/4) := by
    have h := pair_mgf (diff i) (reflected_lip i) s
    simp only [reflected_mean, sub_zero] at h
    refine h.trans ((pow_le_pow_left₀ (Real.cosh_pos _).le
      (Real.cosh_le_exp_half_sq _) _).trans ?_)
    rw [← Real.exp_natCast_mul]
    push_cast
    exact le_of_eq (congrArg Real.exp (by ring))
  let m := n/(2*k+1)
  let center (j : Fin (m+1)) : Fin (n+1) := ⟨min n (j.val*(2*k+1)+k), by omega⟩
  have major (p : WordPair n) :
      Real.exp (f p) ≤ ∑ j : Fin (m+1), Real.exp (s*diff (center j) p) := by
    obtain ⟨i,_,e⟩ := exists_mem_eq_sup' univ_nonempty (fun i : Fin (n+1) => pref i p)
    let j : Fin (m+1) := ⟨i.val/(2*k+1),
      Nat.lt_succ_of_le (Nat.div_le_div_right (show i.val ≤ n by omega))⟩
    have id : i.val % (2*k+1) + j.val*(2*k+1) = i.val := by
      rw [mul_comm j.val]
      exact Nat.mod_add_div _ _
    have lt := Nat.mod_lt i.val (show 0 < 2*k+1 by omega)
    have lim := pref_sensitivity i (center j) k p
      (by simp only [center]; omega) (by simp only [center]; omega)
    refine le_trans ?_ (single_le_sum (f := fun j => Real.exp (s*diff (center j) p))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ j))
    unfold f diagonal
    rw [e,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith only [reflected_le (center j) p,lim]) hs.le
  apply Real.exp_le_exp.mp
  rw [← eq,Real.exp_add,Real.exp_log (by positivity)]
  refine (log_average f).trans ?_
  calc
    avg (fun x => Real.exp (f x)) ≤ avg (fun p => ∑ i : Fin (m+1),
        Real.exp (s*diff (center i) p)) :=
      div_le_div_of_nonneg_right (sum_le_sum fun p _ => major p) (by positivity)
    _ = ∑ i : Fin (m+1), avg (fun p => Real.exp (s*diff (center i) p)) := by
      unfold avg
      rw [sum_comm,sum_div]
    _ ≤ ∑ _i : Fin (m+1), Real.exp (n*s^2/4) := sum_le_sum fun i _ => estimate (center i)
    _ = _ := by simp [m,nsmul_eq_mul]

end LCSThreshold
