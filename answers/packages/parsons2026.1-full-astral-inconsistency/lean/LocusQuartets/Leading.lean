module

public import LocusQuartets.Schedule

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology

theorem small_time : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem time_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin

namespace Leading

variable {f g : ℝ → ℝ} {j k : ℕ} {a b : ℝ}

theorem eventually_pos (h : Leading j f a) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] 0, 0 < f t := by
  filter_upwards [time_pos, (tendsto_order.mp h).1 0 ha] with t ht hf
  simpa only [zero_mul] using (lt_div_iff₀ (pow_pos ht j)).mp hf

theorem at_zero : Leading 0 f a ↔ Tendsto f (𝓝[>] 0) (𝓝 a) := by
  simp [Leading]

theorem zero (j : ℕ) : Leading j (fun _ => 0) 0 := by simp [Leading]

theorem const (a : ℝ) : Leading 0 (fun _ => a) a :=
  at_zero.mpr tendsto_const_nhds

theorem power (j : ℕ) : Leading j (fun t => t^j) 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [time_pos] with t ht
  exact (div_self (pow_ne_zero j ht.ne')).symm

theorem time : Leading 1 (fun t => t) 1 := by simpa using power 1

theorem add (hf : Leading j f a) (hg : Leading j g b) :
    Leading j (fun t => f t + g t) (a + b) := by
  unfold Leading at *
  simpa only [add_div] using hf.add hg

theorem sub (hf : Leading j f a) (hg : Leading j g b) :
    Leading j (fun t => f t - g t) (a - b) := by
  unfold Leading at *
  simpa only [sub_div] using hf.sub hg

theorem mul (hf : Leading j f a) (hg : Leading k g b) :
    Leading (j+k) (fun t => f t * g t) (a*b) := by
  unfold Leading at *
  simpa only [pow_add, div_mul_div_comm] using hf.mul hg

theorem left (hf : Leading j f a) (hg : Leading 0 g b) :
    Leading j (fun t => g t * f t) (b*a) := by
  simpa using hg.mul hf

theorem right (hf : Leading j f a) (hg : Leading 0 g b) :
    Leading j (fun t => f t * g t) (a*b) := hf.mul hg

theorem cmul (hf : Leading j f a) (c : ℝ) :
    Leading j (fun t => c * f t) (c*a) := hf.left (const c)

theorem times (hf : Leading j f a) (c : ℝ) :
    Leading j (fun t => f t * c) (a*c) := hf.right (const c)

theorem lower (hf : Leading j f a) (hk : k < j) : Leading k f 0 := by
  have hp : Tendsto (fun t : ℝ => t^(j-k)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.sub_ne_zero_of_lt hk)] using small_time.pow (j-k)
  unfold Leading at *
  have ht := hf.mul hp
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [time_pos] with t h
  have eq : t^j = t^(j-k)*t^k := by rw [← pow_add, Nat.sub_add_cancel hk.le]
  rw [eq]
  field_simp

theorem bounded (hf : Leading j f 0) (g : ℝ → ℝ) (C : ℝ) (hg : ∀ t, |g t| ≤ C) :
    Leading j (fun t => f t * g t) 0 := by
  unfold Leading at *
  rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
  have h := hf.mul_const C
  rw [zero_mul] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => by
    rw [mul_div_right_comm,norm_mul,Real.norm_eq_abs (g _)]
    exact mul_le_mul_of_nonneg_left (hg t) (norm_nonneg _)) h

theorem exp0 (hf : Leading j f a) (hj : 0 < j) :
    Leading 0 (fun t => Real.exp (f t)) 1 := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (at_zero.mp (hf.lower hj))
  simpa [at_zero, Function.comp_def] using h

end Leading

def expSlope (x : ℝ) : ℝ := if x = 0 then 1 else (Real.exp x - 1) / x

theorem slope_limit : Tendsto expSlope (𝓝 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  rw [Real.exp_zero] at h
  have hc : Tendsto expSlope (𝓝[≠] 0) (𝓝 1) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ (0:ℝ) := ht
    simp [expSlope,hn,div_eq_mul_inv,mul_comm]
  rw [← nhdsNE_sup_pure (0:ℝ)]
  exact tendsto_sup.mpr ⟨hc, by simpa [expSlope] using tendsto_pure_nhds expSlope 0⟩

theorem exp_increment {j : ℕ} (hj : 0 < j) {f : ℝ → ℝ} {a : ℝ} (hf : Leading j f a) :
    Leading j (fun t => Real.exp (f t) - 1) a := by
  have h : Leading 0 (fun t => expSlope (f t)) 1 :=
    Leading.at_zero.mpr (slope_limit.comp (Leading.at_zero.mp (hf.lower hj)))
  have eq : (fun t => f t * expSlope (f t)) = (fun t => Real.exp (f t) - 1) := by
    funext t
    by_cases hh : f t = 0
    · simp [hh]
    · simp only [expSlope,ite_eq_right hh]
      field_simp
  simpa only [eq, mul_one] using hf.right h

theorem event_limit {j : ℕ} (hj : 0 < j) {f : ℝ → ℝ} {a : ℝ} (hf : Leading j f a) (c : ℝ) :
    Leading j (fun t => 1 - Real.exp (-c * f t)) (c*a) := by
  simpa only [zero_sub, neg_sub, neg_mul, neg_neg] using
    (Leading.zero j).sub (exp_increment hj (hf.cmul (-c)))

end LocusQuartets
