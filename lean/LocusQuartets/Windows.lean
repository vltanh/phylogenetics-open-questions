module

public import LocusQuartets.Leading

@[expose] public noncomputable section

namespace LocusQuartets.Rates

open Filter Topology

variable (p : Rates)

theorem first_leading : Leading 2 p.first p.u := by
  unfold first
  simpa using (Leading.power 2).cmul p.u

theorem upper_leading : Leading 2 p.upper p.u := by
  unfold upper
  simpa using p.first_leading.add (((Leading.power 3).cmul 2).lower (k:=2) (by decide))

theorem height_leading : Leading 1 p.height 1 := by
  unfold height
  simpa using
    ((p.upper_leading.lower (k:=1) (by decide)).add Leading.time).add
      ((Leading.power 3).lower (k:=1) (by decide))

theorem load_leading : Leading 1 p.load p.rate := by
  unfold load
  simpa using p.height_leading.cmul p.rate

theorem load_small : ∀ᶠ t in 𝓝[>] 0, p.load t ≤ 1/32 := by
  have h := Leading.at_zero.mp (p.load_leading.lower (k:=0) (by decide))
  exact ((tendsto_order.mp h).2 (1/32) (by norm_num)).mono fun _ ha => ha.le

theorem window_leading {j : ℕ} {x d : ℝ → ℝ} {c : ℝ} (hj : 0 < j)
    (hx : Leading 0 x 0) (hd : Leading j d c) :
    Leading j (fun t => p.window (x t) (d t)) (p.rate * c) := by
  have h : Leading 0 (fun t => Real.exp (p.rate * x t)) 1 := by
    rw [Leading.at_zero]
    simpa [Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp ((Leading.at_zero.mp hx).const_mul p.rate)
  have eq : (fun t => p.window (x t) (d t)) =
      (fun t => Real.exp (p.rate * x t) * (Real.exp (p.rate * d t) - 1)) := by
    funext t
    rw [window,mul_add,Real.exp_add,mul_sub,mul_one]
  rw [eq]
  simpa only [one_mul] using (exp_increment hj (hd.cmul p.rate)).left h

theorem early_leading : Leading 2 p.early (p.rate * p.u) :=
  p.window_leading (by decide) (Leading.zero 0) p.first_leading

theorem middle_leading : Leading 1 p.middle p.rate := by
  unfold middle
  simpa using
    p.window_leading (by decide) (p.upper_leading.lower (by decide)) Leading.time

theorem fringe_leading : Leading 2 p.fringe 0 := by
  have ht := (p.upper_leading.lower (k:=1) (by decide)).add Leading.time
  exact ((p.window_leading (by decide) (p.first_leading.lower (by decide))
    ((Leading.power 3).cmul 2)).add
    (p.window_leading (by decide) (ht.lower (by decide)) (Leading.power 3))).lower
      (by decide)

theorem single_leading {j : ℕ} {w : ℝ → ℝ} {a : ℝ} (hw : Leading j w a) :
    Leading j (fun t => p.single t (w t)) a := by
  simpa only [one_mul, single] using hw.left ((p.load_leading.cmul (-2)).exp0 (by decide))

theorem no_proposals : Leading 0 (fun t => proposals (p.load t) 0) 1 := by
  simpa [proposals] using (p.load_leading.cmul (-1)).exp0 (by decide)

theorem both_leading : Leading 2 p.both (p.rate^2) := by
  unfold both
  simpa only [pow_two,one_mul] using
    (p.middle_leading.mul p.middle_leading).left ((p.load_leading.cmul (-3)).exp0 (by decide))

theorem two_leading : Leading 2 (fun t => proposals (p.load t) 2) (p.rate^2) := by
  have h := exp_increment (by decide) p.load_leading
  simpa only [two_proposals,pow_two,one_mul] using
    (h.mul h).left ((p.load_leading.cmul (-3)).exp0 (by decide))

theorem elsewhere_leading : Leading 2 p.elsewhere 0 := by
  unfold elsewhere
  simpa using p.two_leading.sub p.both_leading

/-- A third or later proposal contributes vanishing mass in units of t²,
even when the conditional score can depend arbitrarily on time. -/
theorem late_leading (v : ℝ → ℕ → ℝ) (hv : ∀ t k, |v t k| ≤ (k+1 : ℝ)^4) :
    Leading 2 (fun t => (∑' k, proposals (p.load t) k * v t k) -
        (proposals (p.load t) 0 * v t 0 + proposals (p.load t) 1 * v t 1 +
         proposals (p.load t) 2 * v t 2)) 0 := by
  have h₃ : Leading 3 (fun t => (p.load t)^3) (p.rate^3) := by
    simpa only [pow_succ, pow_zero, one_mul] using
      (p.load_leading.mul p.load_leading).mul p.load_leading
  have h := (h₃.cmul 512).lower (k:=2) (by decide)
  unfold Leading at *
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [time_pos,p.load_small] with t ht hsmall
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos ht 2)]
  exact div_le_div_of_nonneg_right
    (proposal_tail (p.load_pos ht).le hsmall (v t) (hv t)).2 (sq_nonneg t)

end LocusQuartets.Rates
