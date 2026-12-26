module
public import QuartetApprox.Models
public section
namespace QuartetApprox

/-- Giving a halting computation additional fuel preserves its output. -/
theorem run_add_fuel (M : Machine) (fuel extra : Nat) (c : Config M) (out : List Bool)
    (h : run M fuel c = some out) : run M (fuel+extra) c = some out := by
  induction fuel generalizing c with
  | zero => simp [run] at h
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases hs : M.transition c.state c.here with
    | none => simpa [run, hs] using h
    | some step =>
      rcases step with ⟨next, written, dir⟩
      cases dir <;> simp only [run, hs] at h ⊢ <;>
        exact ih _ h

/-- A sufficient larger budget can be used without changing the output. -/
theorem executes_mono (M : Machine) (input output : List Bool) (a b : Nat)
    (hab : a≤b) (h : executes M input output a) : executes M input output b := by
  have hh := run_add_fuel M a (b-a) _ output h
  simpa only [executes,Nat.add_sub_of_le hab] using hh

/-- Approximation guarantees can be relaxed without changing the machine. -/
theorem polyApprox_mono (arity : Nat) (f g : Nat → ℚ)
    (hfg : ∀ n, f n ≤ g n) (h : polyApprox arity f) : polyApprox arity g := by
  obtain ⟨M, C, d, hM⟩ := h
  refine ⟨M, C, d, ?_⟩
  intro n hn data
  obtain ⟨t, ht, he, hb⟩ := hM n hn data
  refine ⟨t, ht, he, ?_⟩
  intro u hu
  exact (hb u hu).trans (mul_le_mul_of_nonneg_right (hfg n) (by positivity))

end QuartetApprox
