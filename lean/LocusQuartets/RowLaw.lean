module

public import LocusQuartets.FiniteLaw

@[expose] public noncomputable section

namespace LocusQuartets

open MeasureTheory Root

theorem pairsIn_bounds (two : Bool) : 0 < pairsIn two ∧ pairsIn two ≤ 2 := by
  cases two <;> norm_num [pairsIn]

namespace Rates

variable (p : Rates) (agg : Bool) (v : View) (d : Continuation) {t : ℝ}

theorem first_nonneg (t : ℝ) : 0 ≤ p.first t := mul_nonneg p.u_nonneg (sq_nonneg _)

theorem upper_nonneg (ht : 0 < t) : 0 ≤ p.upper t :=
  add_nonneg (p.first_nonneg _) (by positivity)

theorem single_nonneg {w : ℝ} (t : ℝ) (hw : 0 ≤ w) : 0 ≤ p.single t w :=
  mul_nonneg (Real.exp_nonneg _) hw

theorem bothOrders_le : 6 * p.bothOrders ≤ 1 := by
  rw [bothOrders_eq]
  nlinarith [p.hit_pos, p.hit_le]

theorem zero_law (ht : 0 < t) : FiniteLaw (p.zeroRow t v d) := by
  have hc := p.coal_pos
  cases v with
  | transversal q s =>
    exact ((fair_law.guard (FiniteLaw.point (sign s)) (by positivity : 0 ≤ 2*p.coal)
      (p.first_nonneg t)).guard d.zeroClock.law p.clock_pos.le (by positivity)).mul
      (proposals_nonneg (p.load_pos ht).le _)
  | sisters two =>
    exact ((fair_law.guard (FiniteLaw.point 1)
      (mul_nonneg (pairsIn_bounds two).1.le hc.le) ht.le).guard d.zeroClock.law
      p.clock_pos.le (p.upper_nonneg ht)).mul (proposals_nonneg (p.load_pos ht).le _)

theorem early_law (ht : 0 < t) : FiniteLaw (p.earlyRow t agg v d) := by
  have h := p.single_nonneg t (show 0 ≤ p.early t from p.window_nonneg 0 (p.first_nonneg t))
  cases v with
  | transversal q s =>
    have hs : FiniteLaw (shared agg true s) := compare_law _ _ _ _
    exact (((hs.mul (by linarith [p.hit_pos] : 0 ≤ 2*p.hit)).add
      (d.earlyOrdinary.cycle_law.mul (by linarith [p.hit_le]))).guard
      d.earlyClock.law p.clock_pos.le (p.height_pos ht).le).mul h
  | sisters _ => exact d.earlyClock.law.mul h

theorem middle_law (ht : 0 < t) : FiniteLaw (p.middleRow t agg v d) := by
  have h := p.single_nonneg t (show 0 ≤ p.middle t from p.window_nonneg _ ht.le)
  cases v with
  | transversal _ _ =>
    exact (d.longOrdinary.cycle_law.guard d.longClock.law p.clock_pos.le
      (p.upper_nonneg ht)).mul h
  | sisters two =>
    have hs : FiniteLaw (shared agg false .xy) := compare_law _ _ _ _
    have hu := mul_le_mul_of_nonneg_right (pairsIn_bounds two).2 p.hit_pos.le
    exact (((hs.mul (mul_nonneg (pairsIn_bounds two).1.le p.hit_pos.le)).add
      (d.longOrdinary.cycle_law.mul (by linarith [p.hit_le]))).guard
      d.longClock.law p.clock_pos.le (p.height_pos ht).le).mul h

theorem double_law (ht : 0 < t) : FiniteLaw (p.doubleRow t agg v d) := by
  cases v with
  | transversal q _ =>
    have hm : 0 ≤ p.bothOrders := by rw [bothOrders_eq]; positivity
    have h : 0 ≤ p.both t := mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
    exact ((((q.pair_law agg).mul hm).add
      (d.doubleOrdinary.cycle_law.mul (sub_nonneg.mpr p.bothOrders_le))).guard
      d.doubleClock.law p.clock_pos.le (p.height_pos ht).le |>.mul h).add
      (d.outside.law.mul (p.elsewhere_nonneg ht))
  | sisters _ => exact d.outside.law.mul (proposals_nonneg (p.load_pos ht).le _)

theorem stratum_law (ht : 0 < t) (k : ℕ) :
    FiniteLaw (fun f => p.stratum t agg v d f k) := by
  match k with
  | 0 => exact p.zero_law v d ht
  | 1 =>
    have hf : 0 ≤ p.fringe t :=
      add_nonneg (p.window_nonneg _ (by positivity)) (p.window_nonneg _ (by positivity))
    exact ((p.early_law agg v d ht).add (p.middle_law agg v d ht)).add
      (d.fringe.law.mul (p.single_nonneg t hf))
  | 2 => exact p.double_law agg v d ht
  | k+3 => exact (d.later _).law.mul (proposals_nonneg (p.load_pos ht).le _)

theorem stratum_one (t : ℝ) (k : ℕ) :
    p.stratum t agg v d 1 k = proposals (p.load t) k := by
  match k with
  | 0 =>
    cases v <;> simp only [stratum,zeroRow,fair_one, Pi.one_apply,Menu.one,guard_one,mul_one]
  | 1 =>
    cases v <;> simp only [stratum,earlyRow,middleRow,Menu.one,Menu.cycle_one,
      shared_one,mul_one,add_sub_cancel,guard_one,one_proposal]
  | 2 =>
    have h : p.bothOrders * 6 + (1 - 6*p.bothOrders) = 1 := by ring
    cases v <;> simp only [stratum,doubleRow,Profile.pair_one,Menu.one,Menu.cycle_one,
      mul_one,h,guard_one,elsewhere,add_sub_cancel]
  | k+3 => simp [stratum,Menu.one]

/-- The score measure restricted to the stratum of k proposals. -/
def part (ht : 0 < t) (k : ℕ) : Measure ℝ :=
  (p.stratum_law agg v d ht k).choose

theorem part_spec (ht : 0 < t) (k : ℕ) (f : ℝ → ℝ) :
    Integrable f (p.part agg v d ht k) ∧
    (∫ x, f x ∂p.part agg v d ht k) = p.stratum t agg v d f k :=
  (p.stratum_law agg v d ht k).choose_spec f

theorem part_univ (ht : 0 < t) (k : ℕ) :
    p.part agg v d ht k Set.univ = ENNReal.ofReal (proposals (p.load t) k) := by
  obtain ⟨hi,he⟩ := p.part_spec agg v d ht k 1
  have : IsFiniteMeasure (p.part agg v d ht k) :=
    (integrable_const_iff (c := (1:ℝ))).mp hi |>.resolve_left one_ne_zero
  change (∫ _ : ℝ, (1:ℝ) ∂p.part agg v d ht k) = _ at he
  rw [integral_const,smul_eq_mul,mul_one, p.stratum_one] at he
  rw [← he,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Distribution of the projected per-family difference. -/
def law (ht : 0 < t) : Measure ℝ := Measure.sum (p.part agg v d ht)

theorem probability (ht : 0 < t) : IsProbabilityMeasure (p.law agg v d ht) := by
  constructor
  rw [law, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [part_univ]
  have h := proposals_sum (p.load_pos ht).le
  rw [← ENNReal.ofReal_tsum_of_nonneg (proposals_nonneg (p.load_pos ht).le)
    h.summable,h.tsum_eq, ENNReal.ofReal_one]

end Rates

end LocusQuartets
