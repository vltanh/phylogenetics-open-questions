module

public import LocusQuartets.Growth

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology

def wedge : Filter Extension := comap Extension.t (𝓝[>] 0)

namespace Extension

theorem before (u : Extension) : u.a ≤ u.t := by linarith [u.short,u.longer]

theorem after (u : Extension) : 0 < u.a+u.d := add_pos_of_nonneg_of_pos u.start u.longer

theorem time_limit : Tendsto Extension.t wedge (𝓝 0) :=
  small_time.comp (tendsto_comap (f:=Extension.t))

theorem before_limit : Tendsto Extension.a wedge (𝓝 0) :=
  squeeze_zero Extension.start Extension.before time_limit

theorem step_limit : Tendsto Extension.d wedge (𝓝 0) :=
  squeeze_zero (fun u => u.longer.le) (fun u => by linarith [u.short,u.start]) time_limit

theorem step_right : Tendsto Extension.d wedge (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨step_limit,Eventually.of_forall fun u => u.longer⟩

theorem slope_limit (c : ℝ) :
    Tendsto (fun u => (1 - Real.exp (-c * u.d)) / u.d) wedge (𝓝 c) := by
  have h := event_limit (by decide) Leading.time c
  unfold Leading at h
  simpa [Function.comp_def] using h.comp step_right

theorem span_limit : Tendsto (fun u => Rates.span u.t u.a) wedge (𝓝 0) := by
  simpa [Rates.span] using (before_limit.add time_limit).add (time_limit.pow 3)

theorem total_limit :
    Tendsto (fun u => Rates.span u.t (u.a+u.d)) wedge (𝓝 0) := by
  simpa [Rates.span] using
    ((before_limit.add step_limit).add time_limit).add (time_limit.pow 3)

theorem span_pos (u : Extension) : 0 < Rates.span u.t u.a := by
  have := u.time
  have := u.start
  unfold Rates.span
  positivity

theorem total_pos (u : Extension) : 0 < Rates.span u.t (u.a + u.d) := by
  have := u.time
  have := u.after
  unfold Rates.span
  positivity

end Extension

theorem pulse_bounds {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ 1 - Real.exp (-c*d) ∧ 1 - Real.exp (-c*d) ≤ c*d :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hd)),
    by linarith [Real.add_one_le_exp (-c*d)]⟩

theorem exp_at_zero {α : Type*} {l : Filter α} {f : α → ℝ} (h : Tendsto f l (𝓝 0)) (c : ℝ) :
    Tendsto (fun x => Real.exp (c * f x)) l (𝓝 1) := by
  simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (h.const_mul c)

namespace Rates

open Extension

variable (p : Rates)

def fullLoad (u : Extension) := p.rate * span u.t (u.a+u.d)

theorem fullLoad_pos (u : Extension) : 0 < p.fullLoad u :=
  mul_pos p.rate_pos u.total_pos

theorem fullLoad_limit : Tendsto p.fullLoad wedge (𝓝 0) := by
  unfold fullLoad
  simpa using total_limit.const_mul p.rate

theorem old_le (u : Extension) : p.rate * span u.t u.a ≤ p.fullLoad u := by
  apply mul_le_mul_of_nonneg_left _ p.rate_pos.le
  unfold span
  linarith [u.longer]

theorem old_bound (u : Extension) (k : ℕ) :
    0 ≤ p.mass u.t u.a k ∧ p.mass u.t u.a k ≤ (p.fullLoad u)^k := by
  have hz := (mul_pos p.rate_pos u.span_pos).le
  exact ⟨proposals_nonneg hz k, (proposals_le_pow hz k).trans
    (pow_le_pow_left₀ hz (p.old_le u) k)⟩

theorem carried_eq (u : Extension) (k : ℕ) :
    p.carried u k = Real.exp (-p.fullLoad u) *
      (1 - Real.exp (-(p.rate * span u.t u.a)))^k := by
  rw [carried,mass,proposals,← mul_assoc, ← Real.exp_add, fullLoad,span,span]
  ring_nf

theorem fresh_bound (u : Extension) (k : ℕ) :
    |p.fresh u k| ≤ p.rate*u.d*k * (p.fullLoad u)^(k-1) := by
  let r := p.rate * span u.t u.a
  let z := p.fullLoad u
  have hr : 0 < r := mul_pos p.rate_pos u.span_pos
  have hz : 0 < z := p.fullLoad_pos u
  have hl : r ≤ z := p.old_le u
  have h₁ : |1-Real.exp (-r)| ≤ z := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le)))]
    linarith [Real.add_one_le_exp (-r)]
  have h₂ : |1-Real.exp (-z)| ≤ z := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.le)))]
    linarith [Real.add_one_le_exp (-z)]
  have h₃ : |(1 - Real.exp (-z)) - (1 - Real.exp (-r))| ≤ p.rate*u.d := by
    rw [show (1 - Real.exp (-z)) - (1 - Real.exp (-r)) =
        Real.exp (-r) * (1 - Real.exp (-p.rate*u.d)) by
      rw [mul_sub,mul_one,← Real.exp_add]
      have eq : -r + -p.rate*u.d = -z := by unfold r z fullLoad span; ring
      rw [eq]; ring]
    have h := pulse_bounds p.rate_pos.le u.longer.le
    rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) h.1)]
    exact (mul_le_of_le_one_left h.1
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le))).trans h.2
  rw [fresh,carried_eq,mass,proposals]
  change |Real.exp (-z) * _ - Real.exp (-z) * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.le))).trans ?_
  exact (abs_pow_sub_pow_le _ _ k).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg k))
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le h₂ h₁) _)
    (by positivity) (by have := u.longer; have := p.rate_pos; positivity))

end Rates

end LocusQuartets
