module

public import CriticalCensus.Tilt
public import CriticalCensus.Mass

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory ProbabilityTheory

def crossing {d : ℕ} (V : Channel d) (x y z : Vec d) : ℝ :=
  if projection V (x-y) (z-y) ≤ Real.sqrt (form V⁻¹ (x-y)) / 2 then 1 else 0

private theorem density_order {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {x y : Vec d} (hxy : x ≠ y) (z : Vec d) :
    density V (z-x) ≤ density V (z-y) ↔
      projection V (x-y) (z-y) ≤ Real.sqrt (form V⁻¹ (x-y)) / 2 := by
  have hq : 0 < form V⁻¹ (x-y) := by
    simpa [form] using hV.inv.dotProduct_mulVec_pos (sub_ne_zero.mpr hxy)
  have hp : 0 < density V (z-y) := div_pos (Real.exp_pos _) (bell_integral hd hV).2
  have hr := gaussian_ratio hV (x-y) (z-y)
  rw [sub_sub_sub_cancel_right] at hr
  rw [hr, mul_le_iff_le_one_left hp, Real.exp_le_one_iff, sub_nonpos, projection,
    div_le_iff₀ (Real.sqrt_pos_of_pos hq), div_mul_eq_mul_div, ← pow_two, Real.sq_sqrt hq.le]

private theorem weighted_integrable {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {f : Vec d → ℝ} (hf : box f) (hm : Measurable f) (x : Vec d) :
    Integrable (fun z => f z * density V (z-x)) := by
  refine (density_law hd hV x).2.2.1.bdd_mul hm.aestronglyMeasurable (c := 1)
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (hf z).1]
  exact (hf z).2

theorem crossing_optimal {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    (x y : Vec d) :
    box (crossing V x y) ∧ Measurable (crossing V x y) ∧
    ∀ f, box f → Measurable f →
      |average V f x - average V f y| ≤
        average V (crossing V x y) y - average V (crossing V x y) x := by
  have hc : box (crossing V x y) := by
    intro z
    unfold crossing
    split <;> simp
  have hmc : Measurable (crossing V x y) := by
    have hp : Continuous (fun z => projection V (x-y) (z-y)) :=
      (continuous_const.dotProduct
        (continuous_const.matrix_mulVec (continuous_id.sub continuous_const))).div_const _
    exact Measurable.ite (measurableSet_le hp.measurable measurable_const)
      measurable_const measurable_const
  refine ⟨hc, hmc, ?_⟩
  intro f hf hm
  by_cases hxy : x = y
  · simp [hxy]
  have hupper {g : Vec d → ℝ} (hg : box g) (hmg : Measurable g) :
      average V g y - average V g x ≤
        average V (crossing V x y) y - average V (crossing V x y) x := by
    have hi := weighted_integrable hd hV hg hmg
    have hj := weighted_integrable hd hV hc hmc
    unfold average
    rw [← integral_sub (hi y) (hi x), ← integral_sub (hj y) (hj x)]
    refine integral_mono ((hi y).sub' (hi x)) ((hj y).sub' (hj x)) fun z => ?_
    dsimp only
    rw [← mul_sub, ← mul_sub]
    simp only [crossing, ← density_order hd hV hxy z]
    split
    · rename_i hz
      rw [one_mul]
      exact mul_le_of_le_one_left (sub_nonneg.mpr hz) (hg z).2
    · rename_i hz
      rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hg z).1
        (sub_nonpos.mpr (le_of_not_ge hz))
  have hcomp (t : Vec d) : average V (fun z => 1 - f z) t = 1 - average V f t := by
    obtain ⟨_, _, hi, he⟩ := density_law hd hV t
    simp only [average, sub_mul, one_mul, integral_sub hi (weighted_integrable hd hV hf hm t), he]
  have hbox : box (fun z => 1 - f z) :=
    fun z => ⟨sub_nonneg.mpr (hf z).2, sub_le_self _ (hf z).1⟩
  have hlower := hupper hbox (hm.const_sub 1)
  rw [hcomp, hcomp, sub_sub_sub_cancel_left] at hlower
  exact abs_sub_le_iff.mpr ⟨hlower, hupper hf hm⟩

end CriticalCensus
