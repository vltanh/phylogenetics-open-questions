module

public import CriticalCensus.Density

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem average_box {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {f : Vec d → ℝ} (hf : box f) (hm : Measurable f) : box (average V f) := by
  intro x
  obtain ⟨hp,_,hi,he⟩ := density_law hd hV x
  have hfi := hi.bdd_mul hm.aestronglyMeasurable (c := 1)
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf z).1]
      exact (hf z).2)
  constructor
  · exact integral_nonneg fun z => mul_nonneg (hf z).1 (hp z)
  · exact (integral_mono hfi hi fun z => mul_le_of_le_one_left (hp z) (hf z).2).trans_eq he

theorem average_average {d : ℕ} {U V : Channel d} (hd : 0 < d)
    (hU : U.PosDef) (hV : V.PosDef) (T : Channel d)
    (f : Vec d → ℝ) (hf : box f) (hm : Measurable f) (a : Vec d) :
    average U (fun y => average V f (T.mulVec y)) a =
    ∫ z, f z * ∫ u, density U u * density V (z - T.mulVec a - T.mulVec u) := by
  let P := fun y z => density U (y - a) * density V (z - T.mulVec y)
  obtain ⟨hu, huc, hui, _⟩ := density_law hd hU a
  have hvc := (density_law hd hV 0).2.1
  have hT : Continuous T.mulVec := continuous_const.matrix_mulVec continuous_id
  have hp : Continuous (Function.uncurry P) :=
    (huc.comp (continuous_fst.sub continuous_const)).mul
      (hvc.comp (continuous_snd.sub (hT.comp continuous_fst)))
  have hpi : Integrable (Function.uncurry P) (volume.prod volume) := by
    rw [integrable_prod_iff hp.aestronglyMeasurable]
    constructor
    · exact Filter.Eventually.of_forall fun y =>
        (density_law hd hV (T.mulVec y)).2.2.1.const_mul (density U (y-a))
    · refine hui.congr (Filter.Eventually.of_forall fun y => ?_)
      change _ = ∫ z, ‖P y z‖
      have e (z) : ‖P y z‖ = P y z :=
        Real.norm_of_nonneg (mul_nonneg (hu y) ((density_law hd hV (T.mulVec y)).1 z))
      simp only [e, P, integral_const_mul, (density_law hd hV (T.mulVec y)).2.2.2, mul_one]
  let Q := fun y z => f z * P y z
  have hq : Integrable (Function.uncurry Q) (volume.prod volume) :=
    hpi.bdd_mul (hm.comp measurable_snd).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun p => by
        change ‖f p.2‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hf _).1]
        exact (hf _).2)
  calc
    _ = ∫ y, ∫ z, Q y z := by
      unfold average
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      unfold Q P
      ring
    _ = ∫ z, ∫ y, Q y z := integral_integral_swap hq
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      change (∫ y, f z * P y z) = _
      rw [integral_const_mul, ← integral_add_right_eq_self (fun y => P y z) a]
      simp only [P, add_sub_cancel_right, Matrix.mulVec_add, sub_add_eq_sub_sub, sub_right_comm]

end CriticalCensus
