module

public import LocusQuartets.GrowthTime

@[expose] public noncomputable section

namespace LocusQuartets.Rates

open Filter Topology Extension

variable (p : Rates)

def increment (g : Curve) (u : Extension) (k : ℕ) :=
  (p.mass u.t (u.a+u.d) k * (g u.t (u.a+u.d) k).run id -
    p.mass u.t u.a k * (g u.t u.a k).run id) / u.d

def same (u : Extension) (k : ℕ) (x y : ℝ) :=
  (p.carried u k * guardClock (p.pairClock k) u.d x y - p.mass u.t u.a k * x) / u.d

theorem fresh_one_limit :
    Tendsto (fun u => p.fresh u 1 / u.d) wedge (𝓝 p.rate) := by
  have h := ((exp_at_zero total_limit (-p.rate)).mul (exp_at_zero span_limit (-p.rate))).mul
    (Extension.slope_limit p.rate)
  rw [one_mul,one_mul] at h
  apply h.congr
  intro u
  rw [fresh,carried_eq, mass, proposals,pow_one,pow_one, fullLoad,← mul_div_assoc]
  congr 1
  rw [show -(p.rate * span u.t (u.a+u.d)) =
    -p.rate * span u.t u.a + -p.rate * u.d by unfold span; ring,Real.exp_add,
    ← neg_mul p.rate (span u.t u.a), show -p.rate * span u.t (u.a+u.d) =
    -p.rate * span u.t u.a + -p.rate * u.d by unfold span; ring, Real.exp_add]
  ring

theorem pairClock_pos (k : ℕ) : 0 < p.pairClock k := by
  have := p.npos
  have := p.coal_pos
  unfold pairClock
  positivity

theorem same_bound (u : Extension) (k : ℕ) (x y : Menu k) :
    |p.same u k (x.run id) (y.run id)| ≤
      (p.rate + 2*p.pairClock k) * (k+1 : ℝ)^4 * (p.fullLoad u)^k := by
  let a := 1 - Real.exp (-p.rate*u.d)
  let b := 1 - Real.exp (-p.pairClock k*u.d)
  let D : ℝ := (k+1 : ℝ)^4
  have ha : 0 ≤ a ∧ a ≤ p.rate*u.d := pulse_bounds p.rate_pos.le u.longer.le
  have hb : 0 ≤ b ∧ b ≤ p.pairClock k*u.d := pulse_bounds (p.pairClock_pos k).le u.longer.le
  have he := Real.exp_pos (-p.rate*u.d)
  have he' : Real.exp (-p.rate*u.d) ≤ 1 := sub_nonneg.mp ha.1
  have hx : |x.run id| ≤ D := x.bound
  have hy : |y.run id - x.run id| ≤ 2*D :=
    (abs_sub _ _).trans (by linarith [show |y.run id| ≤ D from y.bound])
  have hm := p.old_bound u k
  have eq : p.same u k (x.run id) (y.run id) =
      p.mass u.t u.a k * (Real.exp (-p.rate*u.d) * b * (y.run id - x.run id) -
        a * x.run id) / u.d := by unfold same carried a b guardClock; ring
  rw [eq,abs_div,abs_of_pos u.longer, div_le_iff₀ u.longer,abs_mul,abs_of_nonneg hm.1]
  calc
    _ ≤ p.mass u.t u.a k * (|Real.exp (-p.rate*u.d)*b * (y.run id - x.run id)| +
        |a * x.run id|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hm.1
    _ ≤ p.fullLoad u ^ k * (p.pairClock k*u.d * (2*D) + p.rate*u.d * D) := by
      rw [abs_mul,abs_mul (Real.exp _),abs_of_pos he,abs_of_nonneg hb.1,
        abs_mul,abs_of_nonneg ha.1]
      have hl := (mul_le_of_le_one_left hb.1 he').trans hb.2
      have := ha.1
      have := hb.1
      have := hm.1
      have hn : 0 ≤ D := by unfold D; positivity
      have hz := p.fullLoad_pos u
      exact mul_le_mul hm.2 (add_le_add (mul_le_mul hl hy (abs_nonneg _)
          (mul_nonneg (p.pairClock_pos k).le u.longer.le))
        (mul_le_mul ha.2 hx (abs_nonneg _) (mul_nonneg p.rate_pos.le u.longer.le)))
        (by positivity) (pow_nonneg hz.le k)
    _ = _ := by unfold D; ring

theorem same_limit {k : ℕ} (hk : 0 < k) (x y : Extension → Menu k) :
    Tendsto (fun u => p.same u k ((x u).run id) ((y u).run id)) wedge (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hz := (p.fullLoad_limit.pow k).const_mul ((p.rate+2*p.pairClock k)*(k+1:ℝ)^4)
  rw [zero_pow hk.ne',mul_zero] at hz
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun u => by rw [Real.norm_eq_abs]; exact p.same_bound u k _ _) hz

theorem additional_limit (agg : Bool) (silent clock : Extension → Menu 1) :
    Tendsto (fun u => p.additional u agg (silent u) (clock u) id) wedge
      (𝓝 (2*p.hit * upperBias agg)) := by
  simp only [additional,guardClock,shared_id,sign,ite_true,one_mul,Menu.cycle_id,mul_zero,add_zero]
  have hz := exp_at_zero total_limit (-p.clock)
  have hn : Tendsto (fun u : Extension =>
      (1 - Real.exp (-p.clock * span u.t (u.a+u.d))) * (clock u).run id) wedge (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub hz
    rw [sub_self] at h
    have hg := h.norm.mul_const (((1:ℕ)+1:ℝ)^4)
    rw [norm_zero,zero_mul] at hg
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ hg
    intro u
    rw [norm_mul,Real.norm_eq_abs ((clock u).run id)]
    exact mul_le_mul_of_nonneg_left (clock u).bound (norm_nonneg _)
  simpa only [one_mul,add_zero] using (hz.mul_const (2*p.hit * upperBias agg)).add hn

end LocusQuartets.Rates
