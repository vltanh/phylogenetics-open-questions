module

public import LocusQuartets.GrowthBound

@[expose] public noncomputable section

namespace LocusQuartets.Rates

open Filter Topology Extension

variable {p : Rates} {g : Curve} {agg : Bool}

/-- In the absence of locus proposals a marked merger on either side
of the central split fixes the true quartet. -/
theorem Extends.none (h : p.Extends agg g) :
    Tendsto (fun u => p.increment g u 0) wedge (𝓝 (2*p.coal)) := by
  have hp := exp_at_zero total_limit (-p.rate)
  have hc := exp_at_zero before_limit (-(2*p.coal))
  have hm := exp_at_zero span_limit (-p.rate)
  have he := (((hp.mul hc).mul (Extension.slope_limit (2*p.coal))).sub
    ((hm.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub hc)).mul
      (Extension.slope_limit p.rate)))
  simp only [one_mul, sub_self, zero_mul, sub_zero] at he
  apply he.congr
  intro u
  rw [increment,h.1 _ _ u.time u.after.le u.short,h.1 _ _ u.time u.start u.before]
  unfold guardClock
  rw [show -(2*p.coal)*(u.a+u.d) = -(2*p.coal)*u.a + -(2*p.coal)*u.d by ring,
    Real.exp_add]
  simp only [id_eq,fair_id,mul_zero,zero_add,mul_one,mass,proposals,pow_zero,
    ← neg_mul, show -p.rate * span u.t (u.a + u.d) =
      -p.rate * span u.t u.a + -p.rate * u.d by unfold span; ring,
    Real.exp_add]
  ring

theorem Extends.first (h : p.Extends agg g) :
    Tendsto (fun u => p.increment g u 1) wedge (𝓝 (2*p.birth*upperBias agg)) := by
  choose merge new silent clock he using (fun u => h.2 u 1 (le_refl _))
  have hv := (p.same_limit (k:=1) (by decide) (fun u => g u.t u.a 1) merge).add
    (p.fresh_one_limit.mul (p.additional_limit agg silent clock))
  rw [zero_add, show p.rate * (2 * p.hit * upperBias agg) =
      2*p.birth*upperBias agg by unfold hit; field_simp [p.rate_pos.ne']] at hv
  apply hv.congr
  intro u
  rw [increment,he u id,ite_eq_left rfl,same]
  ring

def estimate (p : Rates) (k : ℕ) (z : ℝ) :=
  ((p.rate + 2*p.pairClock k) * (k+1:ℝ)^4 * z +
    p.rate*k * (k+1:ℝ)^4) * z^(k-1)

theorem Extends.estimate (h : p.Extends agg g) (u : Extension) (k : ℕ) (hk : 2 ≤ k) :
    |p.increment g u k| ≤ p.estimate k (p.fullLoad u) := by
  obtain ⟨merge,new,silent,clock,he⟩ := h.2 u k (by omega)
  have h₁ : |p.fresh u k * new.run id / u.d| ≤
      p.rate*k * (k+1:ℝ)^4 * (p.fullLoad u)^(k-1) := by
    rw [abs_div,abs_of_pos u.longer, div_le_iff₀ u.longer, abs_mul]
    refine (mul_le_mul (p.fresh_bound u k) new.bound (abs_nonneg _)
      ((abs_nonneg _).trans (p.fresh_bound u k))).trans_eq ?_
    ring
  have ha := p.same_bound u k (g u.t u.a k) merge
  have hv : p.increment g u k = p.same u k ((g u.t u.a k).run id) (merge.run id) +
      p.fresh u k * new.run id / u.d := by
    rw [increment,he id,ite_eq_right (show k ≠ 1 by omega),same]
    ring
  rw [hv]
  refine ((abs_add_le _ _).trans (add_le_add ha h₁)).trans_eq ?_
  rw [Rates.estimate,show p.fullLoad u ^ k = p.fullLoad u * p.fullLoad u^(k-1) by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]]
  ring

theorem Extends.higher (h : p.Extends agg g) (n : ℕ) :
    Tendsto (fun u => p.increment g u (n+2)) wedge (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun u => p.estimate (n+2) (p.fullLoad u))
    (fun u => by rw [Real.norm_eq_abs]; exact h.estimate u (n+2) (by omega)) ?_
  have ht : Continuous (fun z => p.estimate (n+2) z) := by unfold Rates.estimate; fun_prop
  have he : p.estimate (n+2) 0 = 0 := by simp [Rates.estimate]
  simpa only [Function.comp_def, he] using ht.continuousAt.tendsto.comp p.fullLoad_limit

theorem estimate_monotone (p : Rates) (k : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hl : z ≤ y) :
    p.estimate k z ≤ p.estimate k y := by
  have := p.rate_pos
  have := p.pairClock_pos k
  have := hz.trans hl
  unfold estimate
  gcongr

theorem estimate_sum (p : Rates) :
    Summable (fun n : ℕ => p.estimate (n+2) (1/128)) := by
  have hz : (0 : ℝ) < 1/128 := by norm_num
  have hl : (1:ℝ)/128 ≤ 1 := by norm_num
  have hr := p.rate_pos
  have hc := p.coal_pos
  let A := (p.rate + 2 * (3*p.n : ℝ)^2 * p.coal) * 3^4 + p.rate*3 * 3^4
  have hv := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left A
  apply Summable.of_nonneg_of_le _ _ hv.summable
  · intro n
    unfold estimate pairClock
    positivity
  intro n
  have hb : (n+2:ℝ)+1 ≤ 3 * (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Nat.cast_succ,pow_succ]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hx : (n+2:ℝ) ≤ 3 * (2:ℝ)^n := by linarith
  have h₁ : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have h₂ : (1:ℝ) ≤ (2^n)^2 := one_le_pow₀ h₁
  unfold estimate pairClock
  rw [show n+2-1 = n+1 by omega,pow_succ (1/128:ℝ)]
  push_cast
  calc
    _ ≤ ((p.rate * (2^n)^2 + 2*((3*(2:ℝ)^n)*p.n)^2 * p.coal) *
        (3*2^n)^4 * 1 + p.rate*(3*2^n) * (3*2^n)^4 * 2^n) *
        ((1/128)^n * 1) := by
      rw [mul_assoc (2:ℝ) _ p.coal]
      have he : p.rate*(n+2:ℝ)*((n+2:ℝ)+1)^4 ≤
          p.rate*(3*2^n)*(3*2^n)^4*2^n := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h₁)
        gcongr
      gcongr
      exact le_mul_of_one_le_right hr.le h₂
    _ = A * (1/2)^n := by
      rw [show (1/2:ℝ)^n = ((2:ℝ)^n)^6 * (1/128)^n by
        rw [← pow_mul,mul_comm n, pow_mul,← mul_pow]; norm_num]
      unfold A
      ring

end LocusQuartets.Rates
