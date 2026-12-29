module

public import RootBlob.ProcessWait

@[expose] public section

noncomputable section

namespace RootBlob.Process

variable {E : Type*} [Fintype E]

variable [DecidableEq E] {K : Kernel E} {S : ℝ} {g d : Weights E}

theorem form_wait (z : E) (s : ℝ) (K : Kernel E) (g w : Weights E) :
    quartetForm (waitIn z s K) g g w w =
      s * quartetForm K g g w w + (1 - s) * quartetForm (resolve z K) g g w w := by
  simp only [form_slices, slice_wait, av, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem wait_excess (h : Good S K) (z : E) (s : ℝ)
    (hg : IsProbability g) (hd : IsProbability d) :
    quartetForm (waitIn z s K) g g d d - 1 / 3 =
      s * (quartetForm K g g d d - 1 / 3) +
      (1 - s) * quartetForm (resolve z K) g g (d - g) (d - g) := by
  rw [quartet_energy_identity _ (wait_laws z s h.laws) _ _ hg.2 hd.2, form_wait,
    quartet_energy_identity _ h.laws _ _ hg.2 hd.2]

theorem resolve_excess (h : Good S K) (z : E) (hg : IsProbability g) (hd : IsProbability d) :
    2 / 3 * S * (d z - g z) ^ 2 ≤ quartetForm (resolve z K) g g (d - g) (d - g) ∧
    (g z = d z → quartetForm (resolve z K) g g (d - g) (d - g) ≤
      quartetForm K g g (d - g) (d - g)) := by
  have hw : (∑ i, (d - g) i) = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hg.2, hd.2, sub_self]
  rw [form_slices, form_slices]
  refine ⟨av_lower hg fun a => av_lower hg fun b =>
    ((resolve_estimates h z a b (d - g)).2 hw).1, ?_⟩
  intro hz
  exact av_mono hg fun a => av_mono hg fun b =>
    ((resolve_estimates h z a b (d - g)).2 hw).2 (sub_eq_zero.mpr hz.symm)

namespace Plan

/-- `lem:plan` Every finite plan preserves quartet laws and the entry and slice bounds. -/
theorem good (p : Plan E) : Good (Real.exp (-p.cost)) p.run := by
  induction p with
  | root => simpa [cost, run] using (Good.uniform (E := E))
  | wait z t ht p ih =>
    rw [cost, neg_add, Real.exp_add, run]
    exact ih.wait (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)) z
  | move M hM p ih => exact ih.route hM

omit [DecidableEq E] in
theorem contrast_nonneg (p : Plan E) (g d : Weights E) : 0 ≤ p.contrast g d := by
  induction p generalizing g d with
  | root => exact le_rfl
  | wait z t ht p ih =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)) (sq_nonneg _))
      (ih g d)
  | move M _ p ih => exact ih _ _

omit [DecidableEq E] in
theorem contrast_eq_zero (p : Plan E) (g d : Weights E) :
    p.contrast g d = 0 ↔ p.Balanced g d := by
  induction p generalizing g d with
  | root => simp [contrast, Balanced]
  | wait z t ht p ih =>
    rw [contrast, Balanced, add_eq_zero_iff_of_nonneg
      (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)) (sq_nonneg _))
      (p.contrast_nonneg g d), ih, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero,
      Real.exp_eq_one_iff, eq_comm (a := d z)]
  | move M _ p ih => exact ih _ _

/-- `thm:separation` The sum of weighted occupancy contrasts gives a quantitative lower bound. -/
theorem separation (p : Plan E) (hg : IsProbability g) (hd : IsProbability d) :
    2 / 3 * Real.exp (-p.cost) * p.contrast g d ≤ quartetForm p.run g g d d - 1 / 3 := by
  induction p generalizing g d with
  | root =>
    simp [cost, contrast, run, form_av, av_const hg, av_const hd]
  | move M hM p ih =>
    rw [run, route_form]
    exact ih (prob_push hM hg) (prob_push hM hd)
  | wait z t ht p ih =>
    have hs : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [cost, contrast, neg_add, Real.exp_add, run, wait_excess p.good _ _ hg hd]
    apply le_trans _ (add_le_add
      (mul_le_mul_of_nonneg_left (ih hg hd) (Real.exp_pos (-t)).le)
      (mul_le_mul_of_nonneg_left (resolve_excess p.good z hg hd).1 (sub_nonneg.mpr hs)))
    linear_combination 2 / 3 * Real.exp (-p.cost) * (d z - g z) ^ 2 * he

theorem at_least_third (p : Plan E) (hg : IsProbability g) (hd : IsProbability d) :
    1 / 3 ≤ quartetForm p.run g g d d :=
  sub_nonneg.mp ((mul_nonneg (by positivity) (p.contrast_nonneg g d)).trans (p.separation hg hd))

theorem balanced_upper (p : Plan E) (hg : IsProbability g) (hd : IsProbability d)
    (hb : p.Balanced g d) : quartetForm p.run g g d d ≤ 1 / 3 := by
  induction p generalizing g d with
  | root => simp [run, form_av, av_const hg, av_const hd]
  | move M hM p ih =>
    rw [run, route_form]
    exact ih (prob_push hM hg) (prob_push hM hd) hb
  | wait z t ht p ih =>
    rw [Balanced] at hb
    have hp := ih hg hd hb.2
    rcases hb.1 with hzero | hz
    · subst t
      rw [run, form_wait]
      simpa using hp
    · have hq := (resolve_excess p.good z hg hd).2 hz
      rw [← quartet_energy_identity _ p.good.laws _ _ hg.2 hd.2] at hq
      rw [← sub_nonpos, run, wait_excess p.good _ _ hg hd]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hp))
        (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (hq.trans (sub_nonpos.mpr hp)))

/-- `thm:separation` Equality holds exactly when every positive interval is balanced. -/
theorem equality_criterion (p : Plan E) (hg : IsProbability g) (hd : IsProbability d) :
    quartetForm p.run g g d d = 1 / 3 ↔ p.Balanced g d := by
  constructor
  · intro heq
    have hl := p.separation hg hd
    rw [heq, sub_self] at hl
    rw [← contrast_eq_zero]
    exact le_antisymm (nonpos_of_mul_nonpos_right hl (by positivity)) (p.contrast_nonneg g d)
  · intro hb
    exact le_antisymm (p.balanced_upper hg hd hb) (p.at_least_third hg hd)

theorem entrance_bounds (p : Plan E) (u v : E) :
    1 / 3 + 2 / 3 * Real.exp (-p.cost) * p.contrast (point u) (point v) ≤ p.run u u v v ∧
    p.run u u v v ≤ 1 - 2 * Real.exp (-p.cost) / 3 ∧
    (p.run u u v v = 1 / 3 ↔ p.Balanced (point u) (point v)) := by
  have hl := p.separation (prob_point u) (prob_point v)
  have he := p.equality_criterion (prob_point u) (prob_point v)
  rw [form_point] at hl he
  exact ⟨by linarith, p.good.upper _ _ _ _, he⟩

end Plan

end RootBlob.Process
