import FixedK80.Main
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace FixedK80

/-- The explicit four-state K80 transition matrix in its two spectral coordinates.
States 0,1 form one transition pair, and states 2,3 the other. -/
def kernel (b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1+b+2*c)/4, (1+b-2*c)/4, (1-b)/4, (1-b)/4;
     (1+b-2*c)/4, (1+b+2*c)/4, (1-b)/4, (1-b)/4;
     (1-b)/4, (1-b)/4, (1+b+2*c)/4, (1+b-2*c)/4;
     (1-b)/4, (1-b)/4, (1+b-2*c)/4, (1+b+2*c)/4]

def transition (m s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := kernel (slow s) (fast m s)

/-- Instantaneous generator: transition rate `(2*m-1)/4`, each transversion rate `1/4`. -/
def generator (m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-1-2*m)/4, (2*m-1)/4, 1/4, 1/4;
     (2*m-1)/4, (-1-2*m)/4, 1/4, 1/4;
     1/4, 1/4, (-1-2*m)/4, (2*m-1)/4;
     1/4, 1/4, (2*m-1)/4, (-1-2*m)/4]

theorem transition_derivative_at_zero (m : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s => transition m s i j) (generator m i j) 0 := by
  have hb : HasDerivAt slow (-1) 0 := by
    change HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  have hc : HasDerivAt (fast m) (-m) 0 := by
    change HasDerivAt (fun x : ℝ => Real.exp (-m*x)) (-m) 0
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-m)).exp
  have ha : HasDerivAt (fun s => (1+slow s+2*fast m s)/4) ((-1-2*m)/4) 0 := by
    convert ((hb.const_add 1).add (hc.const_mul 2)).div_const 4 using 1 <;> ring
  have hd : HasDerivAt (fun s => (1+slow s-2*fast m s)/4) ((2*m-1)/4) 0 := by
    convert ((hb.const_add 1).sub (hc.const_mul 2)).div_const 4 using 1 <;> ring
  have hv : HasDerivAt (fun s => (1-slow s)/4) (1/4) 0 := by
    convert (hb.const_sub 1).div_const 4 using 1 <;> ring
  fin_cases i <;> fin_cases j <;> dsimp [transition, kernel, generator] <;>
    first | exact ha | exact hd | exact hv

theorem kernel_mul (b c d e : ℝ) : kernel b c * kernel d e = kernel (b*d) (c*e) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kernel, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem transition_semigroup (m s t : ℝ) :
    transition m (s+t) = transition m s * transition m t := by
  rw [transition, transition, transition, kernel_mul]
  congr 1
  · simp [slow, Real.exp_add, mul_comm]
  · simp [fast, mul_add, Real.exp_add]

theorem transition_at_zero (m : ℝ) : transition m 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transition, kernel, slow, fast, Matrix.one_apply]

theorem kernel_row_sum (b c : ℝ) (i : Fin 4) : ∑ j, kernel b c i j = 1 := by
  fin_cases i <;> norm_num [kernel, Fin.sum_univ_succ] <;> ring

theorem transition_nonneg {m s : ℝ} (hm : 1/2 ≤ m) (hs : 0 ≤ s)
    (i j : Fin 4) : 0 ≤ transition m s i j := by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    rw [transition_at_zero]
    simp only [Matrix.one_apply]
    split_ifs <;> norm_num
  · obtain ⟨hb,hb1,hc,hc2⟩ := coordinates hm h
    obtain ⟨h0,h1,h2,_⟩ := positive_denominators hb hb1 hc hc2
    fin_cases i <;> fin_cases j <;> dsimp [transition, kernel] <;>
      first
      | exact le_of_lt (div_pos h0 (by norm_num))
      | exact le_of_lt (div_pos h1 (by norm_num))
      | exact le_of_lt (div_pos h2 (by norm_num))

theorem transition_pos {m s : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s)
    (i j : Fin 4) : 0 < transition m s i j := by
  obtain ⟨hb,hb1,hc,hc2⟩ := coordinates hm hs
  obtain ⟨h0,h1,h2,_⟩ := positive_denominators hb hb1 hc hc2
  fin_cases i <;> fin_cases j <;> dsimp [transition, kernel] <;>
    first
    | exact div_pos h0 (by norm_num)
    | exact div_pos h1 (by norm_num)
    | exact div_pos h2 (by norm_num)

/-- This is the actual stationary pair likelihood, summed over all sixteen state pairs. -/
def pairLikelihood (m B C s : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (kernel B C i j / 4) * Real.log (transition m s i j)

theorem pair_likelihood_eq (m B C s : ℝ) :
    pairLikelihood m B C s = logLikelihood m B C s := by
  norm_num [pairLikelihood, logLikelihood, transition, kernel, Fin.sum_univ_succ]
  ring

/-- Mixing evolutionary rates gives exactly the spectral moment coordinates used in the proof. -/
theorem mixture_kernel {ι : Type*} [Fintype ι] (M : RateMixture ι) (m t : ℝ)
    (i j : Fin 4) :
    (∑ k, M.weight k * transition m (t*M.rate k) i j) =
      kernel (laplace M 1 t) (laplace M m t) i j := by
  have hmix (a d e : ℝ) :
      (∑ k, M.weight k * ((a+d*slow (t*M.rate k)+e*fast m (t*M.rate k))/4)) =
        (a+d*laplace M 1 t+e*laplace M m t)/4 := by
    calc
      _ = (∑ k, (a*M.weight k + d*(M.weight k*Real.exp (-1*t*M.rate k)) +
          e*(M.weight k*Real.exp (-m*t*M.rate k))))/4 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        simp only [slow, fast, neg_one_mul, mul_assoc]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, M.weight_sum, mul_one, laplace]
  have ha := hmix 1 1 2
  have hd := hmix 1 1 (-2)
  have hv := hmix 1 (-1) 0
  simp only [one_mul, neg_one_mul, neg_mul, zero_mul, add_zero, ← sub_eq_add_neg] at ha hd hv
  fin_cases i <;> fin_cases j <;> dsimp [transition, kernel] <;>
    first | exact ha | exact hd | exact hv

end FixedK80
