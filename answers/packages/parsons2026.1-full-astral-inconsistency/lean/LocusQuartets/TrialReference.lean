module

public import LocusQuartets.TrialExtension

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open Rates Root
open Species (ReportLaw)

private theorem allocate {k : ℕ} {a b : (ℝ → ℝ) → ℝ} (ha : ReportLaw k a)
    (hb : ReportLaw k b) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    ∃ m : Menu k, ∀ f, y * m.run f = x * a f + (y-x)*b f := by
  rcases (hx.trans hy).eq_or_lt with h|h
  · have he := le_antisymm (hy.trans h.ge) hx
    exact ⟨abstain k,fun f => by rw [← h,he]; ring⟩
  obtain ⟨m,hm⟩ := ReportLaw.choose (div_nonneg hx h.le) ((div_le_one h).mpr hy) ha hb
  exact ⟨m,fun f => by rw [hm]; field_simp⟩

variable (p : Rates) (agg : Bool) {t : ℝ}

/-- If the faster potential pair clock rings, a conditional mixture
of the true vote and an ancestral vote recovers the exact pair clock. -/
private theorem no_birth (ht : 0 < t) :
    ∃ a : Menu 0, ∀ f, guardClock p.clock (2*t^3) (fair f) (a.run f) =
      guardClock (2*p.coal) (2*t^3) (fair f) (f 1) := by
  have hp : 2*p.coal ≤ p.clock := by
    have h : (6:ℝ) ≤ p.n := by exact_mod_cast p.taxa
    exact mul_le_mul_of_nonneg_right (by nlinarith) p.coal_pos.le
  have h := p.coal_pos
  have hx := (pulse_bounds (show 0 ≤ 2*p.coal by positivity) (show 0 ≤ 2*t^3 by positivity)).1
  have hy : 1 - Real.exp (-(2*p.coal)*(2*t^3)) ≤ 1 - Real.exp (-p.clock*(2*t^3)) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp)
      (by positivity))) _
  have h₁ : ReportLaw 0 (fun f => f 1) :=
    (ReportLaw.point (⟨1,0,0⟩ : Report 0)).congr (fun f => by norm_num [Report.diff])
  have hu : ReportLaw 0 fair :=
    (Ballot.uniform.report .xy .xz).congr (fun f => star_compare (by decide) f)
  obtain ⟨a,ha⟩ := allocate h₁ hu hx hy
  refine ⟨a,fun f => ?_⟩
  rw [guardClock,guardClock,ha]
  ring

private theorem fringe_draw (hp : p.u = 0) (ht : 0 < t) :
    ∃ b : Menu 1, ∀ f, p.single t (p.fringe t) * b.run f =
      p.single t (p.window 0 (2*t^3)) * common p agg (compare .xy .xz f) +
      (p.single t (p.fringe t) - p.single t (p.window 0 (2*t^3))) * f 0 := by
  have hx := p.single_nonneg t (p.window_nonneg 0 (show 0 ≤ 2*t^3 by positivity))
  have he : p.first t = 0 := by simp [first,hp]
  have hy : p.single t (p.window 0 (2*t^3)) ≤ p.single t (p.fringe t) := by
    rw [fringe,he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (p.window_nonneg _ (by positivity))) (Real.exp_nonneg _)
  exact allocate ((common_law p agg).report .xy .xz) ⟨abstain 1,abstain_run 1⟩ hx hy

private theorem rest (hp : p.u = 0) (t : ℝ) :
    p.single t (p.middle t) + p.single t (p.fringe t) = p.mass t (2*t^3) 1 := by
  have he : p.single t (p.early t) = 0 := by simp [single,early,window,first,hp]
  rw [mass,← reference_height p hp,← load,← one_proposal,he,zero_add]

/-- At the reference length, the same trial law is represented by a
single set of continuation kernels on the unexposed histories. -/
theorem projected_calibrated (hp : p.u = 0) : p.Calibrated agg (projected p agg .xz) := by
  refine ⟨projected_extends p agg (by decide),fun t ht => ?_⟩
  have hs : 0 ≤ 2*t^3 := by positivity
  obtain ⟨a,ha⟩ := no_birth p ht
  obtain ⟨b,hb⟩ := fringe_draw p agg hp ht
  obtain ⟨d,hd⟩ := (blocks_law p agg).report .xy .xz
  let m := { silent with zeroClock := a, fringe := b, doubleClock := d }
  have hM (k : ℕ) : proposals (p.load t) k = p.mass t (2*t^3) k := by
    rw [load,reference_height p hp,mass]
  refine ⟨m,fun k f => ?_⟩
  rw [projected_run _ _ _ ht hs]
  match k with
  | 0 =>
    have he : p.first t = 0 := by simp [first,hp]
    have h : guardClock (2*p.coal) (p.first t) (fair f) (f (sign .xy)) = fair f := by
      simp [he,guardClock]
    rw [centralTrial,star_compare (by decide),centered_compare (by decide),stratum,zeroRow]
    change _ = proposals (p.load t) 0 * guardClock p.clock (2*t^3)
      (guardClock (2*p.coal) (p.first t) (fair f) (f (sign .xy))) (a.run f)
    rw [h,ha,hM]
    rfl
  | 1 =>
    have he : p.single t (p.early t) = 0 := by simp [single,early,window,first,hp]
    rw [centralTrial,zero_compare,stratum,earlyRow,he,zero_mul,zero_add]
    simp only [middleRow,m,silent,abstain_run,abstain_cycle,guard_same,hb]
    rw [mul_add,← mul_assoc,reference_above p hp ht]
    have hw := reference_above p hp ht
    linear_combination (f 0) * ((rest p hp t).symm - hw)
  | 2 =>
    rw [centralTrial,zero_compare,stratum,doubleRow]
    simp only [m,silent,abstain_run,abstain_cycle,hd,← grouped_compare,guard_same,
      elsewhere,hM]
    rw [mul_add,← mul_assoc,reference_inside p hp ht]
    linear_combination -(f 0) * (reference_inside p hp ht)
  | k+3 =>
    rw [centralTrial,zero_compare,stratum,hM]
    exact congrArg (fun r => p.mass t (2*t^3) (k+3) * r) (abstain_run (k+3) f).symm

end LocusQuartets.Coupling
