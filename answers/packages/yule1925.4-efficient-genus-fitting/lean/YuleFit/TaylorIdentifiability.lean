module
public import YuleFit.TailIntegrals
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open Filter

lemma inverse_shift_limit (r : ℝ) :
    Tendsto (fun k : ℕ => 1/(k+r:ℝ)) atTop (nhds 0) := by
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop r tendsto_natCast_atTop_atTop)

lemma zero_beta_first_coefficient (A B D C : ℝ)
    (bound : ∀ k : ℕ,
      ‖A/(k+2:ℝ)+B/((k+2:ℝ)*(k+3:ℝ))+D/((k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ))‖≤
        C*6/((k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ)*(k+5:ℝ))) : A=0 := by
  have scaled (k : ℕ) : ‖A+B/(k+3:ℝ)+D/((k+3:ℝ)*(k+4:ℝ))‖≤
      C*6/((k+3:ℝ)*(k+4:ℝ)*(k+5:ℝ)) := by
    have h : 0<(k+2:ℝ) := by positivity
    calc _ = ‖(k+2:ℝ)*(A/(k+2:ℝ)+B/((k+2:ℝ)*(k+3:ℝ))+
               D/((k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ)))‖ := by
             congr 1
             field_simp <;> ring
         _ = (k+2:ℝ)*‖A/(k+2:ℝ)+B/((k+2:ℝ)*(k+3:ℝ))+
               D/((k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ))‖ := by rw [norm_mul,Real.norm_of_nonneg h.le]
         _ ≤ (k+2:ℝ)*(C*6/((k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ)*(k+5:ℝ))) :=
             mul_le_mul_of_nonneg_left (bound k) h.le
         _ = C*6/((k+3:ℝ)*(k+4:ℝ)*(k+5:ℝ)) := by field_simp
  have left : Tendsto (fun k : ℕ => ‖A+B/(k+3:ℝ)+D/((k+3:ℝ)*(k+4:ℝ))‖) atTop (nhds ‖A‖) := by
    simpa only [div_eq_mul_inv,mul_inv,one_mul,mul_zero,add_zero] using
      ((tendsto_const_nhds.add ((inverse_shift_limit 3).const_mul B)).add
        (((inverse_shift_limit 3).mul (inverse_shift_limit 4)).const_mul D)).norm
  have right : Tendsto (fun k : ℕ => C*6/((k+3:ℝ)*(k+4:ℝ)*(k+5:ℝ))) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv,mul_inv,one_mul,mul_zero] using
      (((inverse_shift_limit 3).mul (inverse_shift_limit 4)).mul (inverse_shift_limit 5)).const_mul (C*6)
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto left right (Eventually.of_forall scaled))

lemma zero_beta_third_coefficient (D C : ℝ)
    (bound : ∀ k : ℕ, ‖D/((k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ))‖≤
      C*6/((k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ)*(k+5:ℝ))) : D=0 := by
  have scaled (k : ℕ) : ‖D‖≤C*6/(k+5:ℝ) := by
    let P := (k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ)
    have hP : 0<P := by dsimp [P]; positivity
    calc ‖D‖ = P*‖D/P‖ := by rw [norm_div,Real.norm_of_nonneg hP.le]; field_simp
         _ ≤ P*(C*6/(P*(k+5:ℝ))) := mul_le_mul_of_nonneg_left (bound k) hP.le
         _ = C*6/(k+5:ℝ) := by field_simp
  have right : Tendsto (fun k : ℕ => C*6/(k+5:ℝ)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv,one_mul,mul_zero] using (inverse_shift_limit 5).const_mul (C*6)
  exact norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds right (Eventually.of_forall scaled))

/-- Comparing the first and third Taylor coefficients exactly as in the manuscript. -/
lemma vanishing_beta_coefficients (f : ℝ → ℝ)
    (hf : ∀ z ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 3 f z)
    (zero : ∀ k : ℕ, (∫ z : ℝ in 0..1,f z*(1-z)^(k+1))=0) :
    f 0=0 ∧ (deriv f 0=0 → deriv (deriv f) 0=0) := by
  obtain ⟨C,hC,bound⟩ := integrated_taylor_expansion f hf
  have reduced (k : ℕ) :
      ‖f 0/(k+2:ℝ)+deriv f 0/((k+2:ℝ)*(k+3:ℝ))+
        deriv (deriv f) 0/((k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ))‖≤
        C*6/((k+2:ℝ)*(k+3:ℝ)*(k+4:ℝ)*(k+5:ℝ)) := by
    have h := bound (k+1)
    rw [zero k,zero_sub,norm_neg] at h
    norm_num only [Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+1=2 by norm_num,
      show (1:ℝ)+2=3 by norm_num,show (1:ℝ)+3=4 by norm_num,show (1:ℝ)+4=5 by norm_num] at h
    simpa only [add_assoc] using h
  have first := zero_beta_first_coefficient _ _ _ C reduced
  refine ⟨first,fun second => ?_⟩
  apply zero_beta_third_coefficient _ C
  intro k
  simpa only [first,second,zero_div,zero_add] using reduced k

end YuleFit
