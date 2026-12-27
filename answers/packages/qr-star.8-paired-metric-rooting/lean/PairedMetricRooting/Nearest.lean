module
public import PairedMetricRooting.Defs
public import PairedMetricRooting.Contrast
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

theorem nearest_one (a b c ha hb hc η : ℝ) (za : a = 0) (sb : 8*η < |b|)
    (sc : 8*η < |c|) (ea : |ha-a| ≤ 4*η) (eb : |hb-b| ≤ 4*η) (ec : |hc-c| ≤ 4*η) :
    |ha| < |hb| ∧ |ha| < |hc| := by
  rw [za, sub_zero] at ea
  rw [abs_sub_comm] at eb ec
  constructor
  · linarith only [ea, sb, (abs_sub_abs_le_abs_sub b hb).trans eb]
  · linarith only [ea, sc, (abs_sub_abs_le_abs_sub c hc).trans ec]

theorem gap_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ gap s ∧ gap s ≤ gap t := by
  have u : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have v : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (neg_le_neg hst)
  have w : 0 ≤ 1 - Real.exp (-s) / 3 := by linarith
  exact ⟨mul_nonneg (sub_nonneg.mpr u) w,
    mul_le_mul (sub_le_sub_left v _) (by linarith) w (sub_nonneg.mpr (v.trans u))⟩

theorem one_pair {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (A B C : Set Ω)
    (t slack : ℝ) (hA : mscTrue t ^ 2 ≤ μ.real A)
    (hB : μ.real (A ∩ B) ≤ slack) (hC : μ.real (A ∩ C) ≤ slack)
    (hMeas : MeasurableSet A) :
    μ.real (Aᶜ ∪ (A ∩ B) ∪ (A ∩ C)) ≤ 4/3 * Real.exp (-t) + 2*slack := by
  apply (MeasureTheory.measureReal_union_le _ _).trans
  apply (add_le_add (MeasureTheory.measureReal_union_le _ _) hC).trans
  rw [MeasureTheory.probReal_compl_eq_one_sub hMeas]
  linarith only [hA, hB, (gap_and_two_locus t).2]

end PairedMetricRooting
