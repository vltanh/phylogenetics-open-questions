module

public import LocusQuartets.TailSlots

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Slots

open Filter Topology

/-- Survive to the end of a branch, either without a proposal or after
rejecting the first proposal with `u` units of time remaining. Here `R` is
the current proposal rate and `a` the total rate of the active slots. -/
def wait (R a : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(R*t)) + ∫ u in (0:ℝ)..t, (R-a) * Real.exp (-(R*(t-u))) * g u

/-- Probability of no accepted proposal and strictly fewer than `k` clock
rings, beginning after `j` previous proposals. Each rejection raises the
proposal rate by `r`. -/
def survival (r a : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | k+1, j, t => wait (r*(j+1 : ℝ)) a (survival r a k (j+1)) t

private theorem wait_eq (R a : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    wait R a g t =
      Real.exp (-(R*t)) * (1 + ∫ u in (0:ℝ)..t, (R-a) * Real.exp (R*u) * g u) := by
  rw [wait, mul_add, mul_one, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [show -(R*(t-u)) = -(R*t) + R*u by ring, Real.exp_add]
  ring

private theorem survival_continuous (r a : ℝ) (k j : ℕ) :
    Continuous (survival r a k j) := by
  induction k generalizing j with
  | zero => exact continuous_const
  | succ k ih =>
    let R := r*(j+1 : ℝ)
    have hc : Continuous (fun u => (R-a) * Real.exp (R*u) * survival r a k (j+1) u) :=
      (show Continuous (fun u => (R-a) * Real.exp (R*u)) by fun_prop).mul (ih (j+1))
    have hi := intervalIntegral.continuous_primitive
      (μ := MeasureTheory.volume) hc.intervalIntegrable 0
    have e : survival r a (k+1) j =
        fun t => Real.exp (-(R*t)) *
          (1 + ∫ u in (0:ℝ)..t, (R-a) * Real.exp (R*u) * survival r a k (j+1) u) :=
      funext fun t => wait_eq R a (survival r a k (j+1)) t
    rw [e]
    exact (show Continuous (fun t => Real.exp (-(R*t))) by fun_prop).mul
      (continuous_const.add hi)

private theorem wait_exp (R a t : ℝ) :
    wait R a (fun u => Real.exp (-(a*u))) t = Real.exp (-(a*t)) := by
  rw [wait_eq]
  have e : (∫ u in (0:ℝ)..t, (R-a) * Real.exp (R*u) * Real.exp (-(a*u))) =
      Real.exp ((R-a)*t) - 1 := by
    have id (u : ℝ) : (R-a) * Real.exp (R*u) * Real.exp (-(a*u)) =
        (R-a) * Real.exp ((R-a)*u) := by
      rw [mul_assoc, ← Real.exp_add, show R*u + -(a*u) = (R-a)*u by ring]
    simp_rw [id]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.mul_integral_comp_mul_left (f := Real.exp),
      integral_exp, mul_zero, Real.exp_zero]
  rw [e, add_sub_cancel, ← Real.exp_add, show -(R*t) + (R-a)*t = -(a*t) by ring]

/-- Probability generating function of the proposal count at time u. -/
def proposalMoment (r c u : ℝ) := (c + (1-c) * Real.exp (r*u))⁻¹

theorem proposalMoment_sum {r c t : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hm : 0 < c + (1-c)*Real.exp (r*t)) :
    HasSum (fun k => proposals (r*t) k * c^k) (proposalMoment r c t) := by
  let p := Real.exp (-(r*t))
  have he : 1 - (1-p)*c = p*(c + (1-c)*Real.exp (r*t)) := by
    have hp : p*Real.exp (r*t) = 1 := by
      unfold p
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (c-1)*hp
  have hp : 0 < p := Real.exp_pos _
  have hlo : 0 ≤ (1-p)*c :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr ht)))) hc
  have hhi : (1-p)*c < 1 := sub_pos.mp (he.symm ▸ mul_pos hp hm)
  have hs := (hasSum_geometric_of_lt_one hlo hhi).mul_left p
  rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hs
  exact hs.congr_fun fun k => by rw [mul_pow, ← mul_assoc]; rfl

theorem proposalMoment_deriv {r c u : ℝ} (hu : 0 < c + (1-c) * Real.exp (r*u)) :
    HasDerivAt (proposalMoment r c)
      (r * proposalMoment r c u * (c * proposalMoment r c u - 1)) u := by
  have hd : HasDerivAt (fun t => c + (1-c)*Real.exp (r*t))
      ((1-c)*(Real.exp (r*u)*r)) u := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' u).const_mul r).exp).const_mul (1-c)).const_add c
  convert hd.inv hu.ne' using 1
  · rfl
  unfold proposalMoment
  field_simp
  ring

private theorem moment_pos {r c t : ℝ} (hr : 0 ≤ r) (hc : 1 < c)
    (hm : 0 < c + (1-c)*Real.exp (r*t)) {u : ℝ} (hu : u ≤ t) :
    0 < c + (1-c)*Real.exp (r*u) :=
  hm.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hr)) (by linarith)) _)

private def bound (r c : ℝ) (k j : ℕ) (u : ℝ) :=
  (c⁻¹)^k * (proposalMoment r c u)^(j+1)

private theorem bound_integral {r c t : ℝ} (hr : 0 ≤ r) (hc : 1 < c) (ht : 0 ≤ t)
    (hm : 0 < c + (1-c)*Real.exp (r*t)) (k j : ℕ) :
    let R := r*(j+1 : ℝ)
    let g (u : ℝ) := R * Real.exp (-(R*(t-u))) * bound r c k (j+1) u
    IntervalIntegrable g MeasureTheory.volume 0 t ∧
      (∫ u in (0:ℝ)..t, g u) ≤ bound r c (k+1) j t := by
  intro R g
  let F (u : ℝ) := Real.exp (-(R*(t-u))) * bound r c (k+1) j u
  have hd (u : ℝ) (hu : u ∈ Set.uIcc (0:ℝ) t) : HasDerivAt F (g u) u := by
    have hpos := moment_pos hr hc hm ((Set.uIcc_of_le ht ▸ hu : u ∈ Set.Icc 0 t).2)
    have h₁ := ((proposalMoment_deriv hpos).pow (j+1)).const_mul ((c⁻¹)^(k+1))
    have h₂ : HasDerivAt (fun x => Real.exp (-(R*(t-x)))) (Real.exp (-(R*(t-u)))*R) u := by
      simpa using ((((hasDerivAt_id' u).const_sub t).const_mul R).neg).exp
    have hcp : 0 < c := by linarith
    convert h₂.mul h₁ using 1
    · rfl
    simp only [g, bound, R, Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
    field_simp
    ring
  have hcont : ContinuousOn g (Set.uIcc 0 t) := by
    have h₁ : ContinuousOn (proposalMoment r c) (Set.uIcc 0 t) := by
      intro u hu
      exact (proposalMoment_deriv (moment_pos hr hc hm
        ((Set.uIcc_of_le ht ▸ hu : u ∈ Set.Icc 0 t).2))).continuousAt.continuousWithinAt
    unfold g bound
    exact (show Continuous (fun u => R * Real.exp (-(R*(t-u)))) by fun_prop).continuousOn.mul
      (continuousOn_const.mul (h₁.pow _))
  have hi := hcont.intervalIntegrable (μ := MeasureTheory.volume)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hc' : 0 < c := by linarith
  have hF : 0 ≤ F 0 := by simp [F, bound, proposalMoment]; positivity
  exact (sub_le_self _ hF).trans (le_of_eq (by simp [F]))

/-- A geometric truncation bound for the rejected proposals. The parameter
`c` may be any value above one inside the domain of the proposal moment. -/
theorem survival_error {r a t c : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hc : 1 < c) (hm : 0 < c + (1-c)*Real.exp (r*t)) (k j : ℕ) (hle : a ≤ r*(j+1 : ℝ)) :
    ‖survival r a k j t - Real.exp (-(a*t))‖ ≤
      (c⁻¹)^k * (proposalMoment r c t)^(j+1) := by
  induction k generalizing j t with
  | zero =>
    rw [survival, zero_sub, norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _),
      pow_zero, one_mul]
    refine (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha ht))).trans
      (one_le_pow₀ ((one_le_inv₀ hm).mpr ?_))
    have he := Real.one_le_exp_iff.mpr (mul_nonneg hr ht)
    nlinarith
  | succ k ih =>
    let R := r*(j+1 : ℝ)
    have hR : 0 ≤ R := ha.trans hle
    have hle' : a ≤ r*((↑(j+1 : ℕ))+1 : ℝ) := by
      rw [Nat.cast_succ]
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) hr)
    have hcont : Continuous (fun u => (R-a) * Real.exp (-(R*(t-u)))) := by fun_prop
    have h₁ : Continuous (fun u => (R-a) * Real.exp (-(R*(t-u))) * survival r a k (j+1) u) :=
      hcont.mul (survival_continuous r a k (j+1))
    have h₂ : Continuous (fun u => (R-a) * Real.exp (-(R*(t-u))) * Real.exp (-(a*u))) :=
      hcont.mul (by fun_prop)
    change ‖wait R a (survival r a k (j+1)) t - Real.exp (-(a*t))‖ ≤ _
    rw [← wait_exp R a t, wait, wait, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
    obtain ⟨hi,hb⟩ := bound_integral hr hc ht hm k j
    refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_ hi).trans hb
    refine Eventually.of_forall fun u hu => ?_
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg
      (mul_nonneg (sub_nonneg.mpr hle) (Real.exp_nonneg _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (sub_le_self R ha) (Real.exp_nonneg _))
      (ih hu.1.le (moment_pos hr hc hm hu.2) (j+1) hle') (norm_nonneg _)
      (mul_nonneg hR (Real.exp_nonneg _))

/-- The active slots have exponential waiting time with rate `a`, beginning
after any number of earlier proposals and for any finite time horizon. -/
theorem survival_limit {r a t : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (j : ℕ) (hle : a ≤ r*(j+1 : ℝ)) :
    Tendsto (fun k => survival r a k j t) atTop (𝓝 (Real.exp (-(a*t)))) := by
  let c := 1 + Real.exp (-(r*t))
  have hc : 1 < c := lt_add_of_pos_right _ (Real.exp_pos _)
  have hm : 0 < c + (1-c)*Real.exp (r*t) := by
    have he : Real.exp (-(r*t)) * Real.exp (r*t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    unfold c
    nlinarith [Real.exp_pos (-(r*t))]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith : 0 ≤ c))
    (inv_lt_one_of_one_lt₀ hc)).mul_const ((proposalMoment r c t)^(j+1))
  rw [zero_mul] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => survival_error hr ha ht hc hm k j hle) h

/-- Between species splits, a population of live loci has the ordinary
exponential waiting law for its first birth or loss. -/
theorem Reachable.waiting {d j : ℕ} {l : Population d} (h : Reachable d j l)
    {b c t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Tendsto (fun k => survival (d*(b+c)) (l.length*(b+c)) k j t)
      atTop (𝓝 (Real.exp (-(l.length*(b+c)*t)))) := by
  refine survival_limit (by positivity) (by positivity) ht j ?_
  rw [mul_right_comm (d : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.slots) (by positivity)

end LocusQuartets.Slots
