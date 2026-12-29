module

public import SpectralRecovery.MarkedData
public import SpectralRecovery.Integration

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Marked
noncomputable section
open scoped Classical

open MeasureTheory Sequence

variable {P Q R X : Finset ℝ} {f g : ℝ → ℝ}

/-- `lem:path` The additive killing rate decreases when two blocks merge in their shared population. -/
theorem rate_drop (κ n other u v : ℝ) (hk : 0 < κ) (hn : 2 ≤ n) (hw : v ≤ u) :
    κ*((n-1)*(n-2)/2) + other + v < κ*(n*(n-1)/2) + other + u := by
  nlinarith [mul_pos hk (show 0 < n-1 by linarith)]

theorem continuous_expansion (h : Expansion P f) : Continuous f := by
  induction h with
  | basis => unfold wait; fun_prop
  | add _ _ ih jh => exact ih.add jh
  | scale _ _ ih => exact continuous_const.mul ih

theorem basis_step (r s : ℝ) (hs : r < s) :
    step r (wait s) = fun t => (r-s)⁻¹ * (wait s t + -1 * wait r t) := by
  have hne : r-s ≠ 0 := sub_ne_zero.mpr hs.ne
  funext t
  have eq : (fun u => wait s u * wait r (t-u)) =
      fun u => Real.exp ((r-s)*u) * Real.exp (-r*t) := by
    funext u
    unfold wait
    rw [← Real.exp_add,← Real.exp_add]
    ring_nf
  rw [step,eq,intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_left
    Real.exp hne,integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
  unfold wait
  rw [mul_assoc,sub_mul,←Real.exp_add,show (r-s)*t + -r*t = -s*t by ring]
  ring

theorem expand_step (r : ℝ) (h : Expansion P f) (lt : ∀ s ∈ P, r < s) :
    Expansion (insert r P) (step r f) := by
  induction h with
  | basis s hs =>
      rw [basis_step _ _ (lt _ hs)]
      exact .scale _ (.add (.basis _ (Finset.mem_insert_of_mem hs))
        (.scale _ (.basis _ (Finset.mem_insert_self _ _))))
  | @add f g h h' ih jh =>
      have e : step r (fun t => f t + g t) = fun t => step r f t + step r g t := by
        funext t
        simp only [step,add_mul]
        have hf := continuous_expansion h
        have hg := continuous_expansion h'
        apply intervalIntegral.integral_add <;> apply Continuous.intervalIntegrable <;>
          unfold wait <;> fun_prop
      rw [e]
      exact ih.add jh
  | @scale a f h ih =>
      have e : step r (fun t => a*f t) = fun t => a*step r f t := by
        funext t
        simp only [step, mul_assoc,intervalIntegral.integral_const_mul]
      rw [e]
      exact .scale a ih

/-- `lem:path` A coalescent path contributes a linear combination of its holding exponentials. -/
theorem path_expansion (h : Path P f) : Expansion P f := by
  induction h with
  | one r => exact .basis _ (Finset.mem_singleton_self _)
  | next r _ lt ih => exact expand_step r ih lt

theorem phase_expansion (a : ℝ) (b : Option ℝ) (h : Expansion P f) (j : Expansion Q g)
    (diff : ∀ u ∈ P, ∀ v ∈ Q, u-v ∈ R) :
    Expansion R (phase a b f g) := by
  induction h with
  | basis u hu =>
    induction j with
    | basis v hv =>
      have h : phase a b (wait u) (wait v) =
          fun t => Real.exp (u*a-v*b.getD 0) * wait (u-v) t := by
        funext t
        unfold phase wait
        rw [← Real.exp_add,← Real.exp_add]
        ring_nf
      rw [h]
      exact .scale _ (.basis _ (diff _ hu _ hv))
    | add _ _ ih jh => unfold phase at *; simpa only [mul_add] using ih.add jh
    | scale c _ ih => unfold phase at *; simpa only [mul_left_comm c] using ih.scale c
  | add _ _ ih jh => unfold phase at *; simpa only [add_mul] using ih.add jh
  | scale c _ ih => unfold phase at *; simpa only [mul_assoc] using ih.scale c

end
end SpectralRecovery.Marked
