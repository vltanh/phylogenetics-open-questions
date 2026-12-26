module

public import InversionMoments.Eigen

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n L : ℕ} {eta : Fin L → ℝ} {k : ℕ} {f : Order n → ℂ}

theorem scaled_random (eta : Fin L → ℝ) (a : ℂ) (f : Order n → ℂ) (X : Order n) :
    randomEvent eta (fun Y => a * f Y) X = a * randomEvent eta f X := by
  unfold randomEvent
  split
  · rfl
  simp only [uniformStart,← mul_sum,← mul_div_assoc]
  rw [mul_sum _ _ a]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

theorem conditional_mean (eta : Fin L → ℝ) (f : Order n → ℂ) (q : ℂ)
    (hf : ∀ X, randomEvent eta f X = q * f X) (m : ℕ) (X : Order n) :
    repeatEvents eta f m X = q^m * f X := by
  induction m generalizing X with
  | zero => simp [repeatEvents]
  | succ m ih =>
    rw [repeatEvents,funext ih,scaled_random,hf,pow_succ,mul_assoc]

theorem poisson_generating (mu q : ℝ) :
    HasSum (fun m : ℕ => (poissonMass mu m : ℂ) * (q : ℂ)^m)
      (Real.exp (mu * (q - 1)) : ℂ) := by
  have s := (NormedSpace.expSeries_div_hasSum_exp ((mu : ℂ)*q)).mul_left (Real.exp (-mu) : ℂ)
  rw [← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,← Complex.exp_add] at s
  rw [Complex.ofReal_exp,show ((mu * (q - 1) : ℝ) : ℂ) =
    ((-mu : ℝ) : ℂ) + (mu : ℂ) * q by push_cast; ring]
  refine s.congr_fun fun m => ?_
  rw [poissonMass,mul_pow]
  push_cast; ring

theorem poisson_normalized (mu : ℝ) (h : 0 ≤ mu) :
    (∀ m, 0 ≤ poissonMass mu m) ∧ HasSum (poissonMass mu) 1 := by
  refine ⟨fun m => by unfold poissonMass; positivity,?_⟩
  have s := (NormedSpace.expSeries_div_hasSum_exp mu).mul_left (Real.exp (-mu))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,Real.exp_zero] at s
  refine s.congr_fun fun m => ?_
  unfold poissonMass
  ring

theorem rate_exponent (hn : 0 < n) (heta : ∀ j, 0 ≤ eta j) (k : ℕ) :
    (n : ℝ) * exposure eta * (rateFactor n k eta - 1) = -intensity (angle n k) eta := by
  unfold rateFactor
  by_cases e : exposure eta = 0
  · have a := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => heta i)).mp e
    have f : ∀ i, eta i = 0 := fun i => a i (mem_univ i)
    simp [e,intensity,f]
  have a : (n : ℝ)*exposure eta ≠ 0 := mul_ne_zero (by positivity) e
  rw [sub_right_comm,sub_self,zero_sub,mul_neg,mul_div_cancel₀ _ a]

theorem edge_mean (n L k : ℕ) (hn : 0 < n) (eta : Fin L → ℝ)
    (heta : ∀ j, 0 ≤ eta j) (f : Order n → ℂ)
    (hf : ∀ X, randomEvent eta f X = (rateFactor n k eta : ℂ) * f X) (X : Order n) :
    HasSum (fun m : ℕ => (poissonMass (n * exposure eta) m : ℂ) * repeatEvents eta f m X)
      ((expectedMoment (angle n k) eta : ℂ) * f X) := by
  have s := (poisson_generating (n*exposure eta) (rateFactor n k eta)).mul_right (f X)
  rw [rate_exponent hn heta] at s
  refine s.congr_fun fun m => ?_
  rw [conditional_mean eta f _ hf,mul_assoc]

end InversionMoments
