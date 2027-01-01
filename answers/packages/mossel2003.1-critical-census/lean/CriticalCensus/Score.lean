module

public import CriticalCensus.Density
public import CriticalCensus.Shift

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def weightedScore {d : ℕ} (V : Channel d) (x a z : Vec d) : ℝ :=
  density V (z-x) * dotProduct a (V⁻¹.mulVec (z-x))

theorem score_moments {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    (x a : Vec d) :
    Integrable (weightedScore V x a) ∧ (∫ z, weightedScore V x a z) = 0 := by
  constructor
  · obtain ⟨hx, hc, hi, _⟩ := density_law hd hV x
    obtain ⟨hp, _, hip, _⟩ := density_law hd hV (x + a)
    obtain ⟨hm, _, him, _⟩ := density_law hd hV (x - a)
    have hcont : Continuous (weightedScore V x a) :=
      (hc.comp (continuous_id.sub continuous_const)).mul
        (continuous_const.dotProduct (continuous_const.matrix_mulVec
          (continuous_id.sub continuous_const)))
    have hmajor := (hip.add him).add (hi.mul_const (form V⁻¹ a / 2))
    refine hmajor.mono' hcont.aestronglyMeasurable (.of_forall fun z => ?_)
    have hplus := density_support hV x a z
    have hminus := density_support hV x (-a) z
    have hform : form V⁻¹ (-a) = form V⁻¹ a := by
      simp only [form, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    rw [neg_dotProduct, hform, ← sub_eq_add_neg x a] at hminus
    simp only [Pi.add_apply, Real.norm_eq_abs, weightedScore, abs_le]
    constructor
    · linarith only [hminus, hp z, hx z]
    · linarith only [hplus, hm z, hx z]
  · have hreflect (z : Vec d) : weightedScore V x a (x + x - z) = -weightedScore V x a z := by
      have h : x + x - z - x = -(z - x) := by abel
      simp only [weightedScore, h, density, bell, form, Matrix.mulVec_neg,
        neg_dotProduct, dotProduct_neg, neg_neg, mul_neg]
    have heq := integral_sub_left_eq_self (weightedScore V x a) volume (x + x)
    simpa only [hreflect, integral_neg, neg_eq_self] using heq

end CriticalCensus
