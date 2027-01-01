module

public import CriticalCensus.Mass
public import CriticalCensus.Score

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

variable {d : ℕ} {V : Channel d} {f g : Vec d → ℝ}

private theorem integrable_test_mul (hf : box f) (hm : Measurable f) (hg : Integrable g) :
    Integrable (fun z => f z * g z) := by
  refine hg.bdd_mul hm.aestronglyMeasurable (c := 1) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (hf z).1]
  exact (hf z).2

private theorem complement_integral (hf : box f) (hm : Measurable f) (hg : Integrable g) :
    (∫ z, (1 - f z) * g z) = (∫ z, g z) - ∫ z, f z * g z := by
  simp only [sub_mul, one_mul, integral_sub hg (integrable_test_mul hf hm hg)]

private theorem score_vector (hd : 0 < d) (hV : V.PosDef) (hf : box f) (hm : Measurable f)
    (x : Vec d) :
    ∃ u : Vec d, ∀ a, dotProduct u a = ∫ z, f z * weightedScore V x a z := by
  let w (i : Fin d) (z : Vec d) := f z * weightedScore V x (Pi.single i 1) z
  have hw (i : Fin d) : Integrable (w i) :=
    integrable_test_mul hf hm (score_moments hd hV x (Pi.single i 1)).1
  refine ⟨fun i => ∫ z, w i z, fun a => ?_⟩
  rw [dotProduct_comm]
  unfold dotProduct
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hw i).const_mul (a i))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [w, weightedScore, single_dotProduct, one_mul]
  rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem average_support (hd : 0 < d) (hV : V.PosDef) (hf : box f) (hm : Measurable f)
    (x a : Vec d) :
    average V f x + (∫ z, f z * weightedScore V x a z) - form V⁻¹ a / 2 ≤
      average V f (x+a) := by
  let q := form V⁻¹ a / 2
  have hq : 0 ≤ q := by
    apply div_nonneg _ zero_le_two
    simpa [form] using hV.inv.posSemidef.dotProduct_mulVec_nonneg a
  have hp := integrable_test_mul hf hm (density_law hd hV x).2.2.1
  have hs := integrable_test_mul hf hm (score_moments hd hV x a).1
  have ht := integrable_test_mul hf hm (density_law hd hV (x+a)).2.2.1
  calc
    _ ≤ average V f x + (∫ z, f z * weightedScore V x a z) - average V f x * q :=
      sub_le_sub_left (mul_le_of_le_one_left hq (average_box hd hV hf hm x).2) _
    _ = ∫ z, (f z * density V (z-x) + f z * weightedScore V x a z -
          f z * density V (z-x) * q) := by
      rw [integral_sub (hp.fun_add hs) (hp.mul_const q), integral_add hp hs, integral_mul_const]
      rfl
    _ ≤ _ := by
      refine integral_mono ((hp.fun_add hs).sub' (hp.mul_const q)) ht fun z => ?_
      calc
        _ = f z * (density V (z-x) * (1 + dotProduct a (V⁻¹.mulVec (z-x)) - q)) := by
          simp only [weightedScore]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (density_support hV x a z) (hf z).1

theorem gaussian_remainder {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    (f : Vec d → ℝ) (hf : box f) (hm : Measurable f) (x : Vec d) :
    ∃ u : Vec d, ∀ a, |average V f (x+a) - average V f x - dotProduct u a| ≤
      form V⁻¹ a / 2 := by
  obtain ⟨u, hu⟩ := score_vector hd hV hf hm x
  refine ⟨u, fun a => ?_⟩
  have hc : box (fun z => 1 - f z) :=
    fun z => ⟨sub_nonneg.mpr (hf z).2, sub_le_self _ (hf z).1⟩
  have hcomp (y : Vec d) : average V (fun z => 1 - f z) y = 1 - average V f y := by
    obtain ⟨_, _, hi, he⟩ := density_law hd hV y
    unfold average
    rw [complement_integral hf hm hi, he]
  have hl := average_support hd hV hf hm x a
  have hr := average_support hd hV hc (hm.const_sub 1) x a
  obtain ⟨hi, he⟩ := score_moments hd hV x a
  rw [hcomp, hcomp, complement_integral hf hm hi, he] at hr
  rw [hu a, abs_le]
  constructor <;> linarith

end CriticalCensus
