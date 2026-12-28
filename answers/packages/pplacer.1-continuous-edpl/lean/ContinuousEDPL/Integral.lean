import ContinuousEDPL.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open intervalIntegral
namespace ContinuousEDPL

lemma integral_abs_sub (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∫ y in (0:ℝ)..1, |x-y|) = x^2-x+1/2 := by
  have h0 : (∫ y in (0:ℝ)..x, |x-y|) = x^2/2 := by
    calc
      (∫ y in (0:ℝ)..x, |x-y|) = ∫ y in (0:ℝ)..x, x-y := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx.1] at hy
        exact abs_of_nonneg (sub_nonneg.mpr hy.2)
      _ = x^2/2 := by
        rw [intervalIntegral.integral_sub (f := fun _ : ℝ => x) (g := fun y : ℝ => y)
          (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
        simp only [integral_const, integral_id, smul_eq_mul]
        ring
  have h1 : (∫ y in x..(1:ℝ), |x-y|) = 1/2-x+x^2/2 := by
    calc
      (∫ y in x..(1:ℝ), |x-y|) = ∫ y in x..(1:ℝ), y-x := by
        apply integral_congr
        intro y hy
        rw [Set.uIcc_of_le hx.2] at hy
        change |x-y| = y-x
        rw [abs_of_nonpos (sub_nonpos.mpr hy.1)]
        ring
      _ = 1/2-x+x^2/2 := by
        rw [intervalIntegral.integral_sub (f := fun y : ℝ => y) (g := fun _ : ℝ => x)
          (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
        simp only [integral_const, integral_id, smul_eq_mul, one_pow]
        ring
  have h := integral_add_adjacent_intervals (μ := MeasureTheory.volume) (f := fun y : ℝ => |x-y|)
    ((continuous_const.sub continuous_id).abs.intervalIntegrable 0 x)
    ((continuous_const.sub continuous_id).abs.intervalIntegrable x 1)
  rw [h0,h1] at h
  linarith

lemma integral_abs_sub_double :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, |x-y|) = 1/3 := by
  calc
    _ = ∫ x in (0:ℝ)..1, x^2-x+1/2 := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
      exact integral_abs_sub x hx
    _ = 1/3 := by
      rw [intervalIntegral.integral_add (f := fun x : ℝ => x^2-x) (g := fun _ : ℝ => 1/2)
          (((continuous_id.pow 2).sub continuous_id).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)]
      rw [intervalIntegral.integral_sub (f := fun x : ℝ => x^2) (g := fun x : ℝ => x)
        ((continuous_id.pow 2).intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
      norm_num [integral_pow, integral_id, integral_const]

end ContinuousEDPL

namespace ContinuousEDPL

-- BEGIN INTERNAL FORMULA
/-- Inner integral, extended polynomially outside the integration interval. -/
noncomputable def innerFormula : Shape → Shape → ℝ → ℝ
  | .proximal, .proximal, _ => 0
  | .proximal, .distal, _ => 1
  | .proximal, .uniform, _ => 1/2
  | .distal, .proximal, _ => 1
  | .distal, .distal, _ => 0
  | .distal, .uniform, _ => 1/2
  | .uniform, .proximal, t => t
  | .uniform, .distal, t => 1-t
  | .uniform, .uniform, t => t^2-t+1/2
-- END INTERNAL FORMULA

lemma coord_continuous (a : Shape) : Continuous (coord a) := by
  change Continuous (fun t : ℝ => coord a t)
  cases a <;> simp only [coord] <;> fun_prop

lemma innerFormula_continuous (a b : Shape) : Continuous (innerFormula a b) := by
  change Continuous (fun t : ℝ => innerFormula a b t)
  cases a <;> cases b <;> simp only [innerFormula] <;> fun_prop

lemma integral_coord (a b : Shape) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (∫ v in (0:ℝ)..1, |coord a u - coord b v|) = innerFormula a b u := by
  cases a <;> cases b
  all_goals simp only [coord, innerFormula]
  all_goals try { norm_num [integral_const] }
  · simpa using integral_abs_sub 0 (by norm_num)
  · simpa using integral_abs_sub 1 (by norm_num)
  · simp [integral_const, abs_of_nonneg hu.1]
  · simp [integral_const, abs_of_nonpos (sub_nonpos.mpr hu.2)]
  · simpa using integral_abs_sub u hu

lemma integral_innerFormula (a b : Shape) :
    (∫ u in (0:ℝ)..1, innerFormula a b u) = pairIntegral a b := by
  unfold pairIntegral
  apply integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hu
  exact (integral_coord a b u hu).symm

lemma pairIntegral_formula (a b : Shape) :
    pairIntegral a b =
      distalFlag a + distalFlag b - 2*distalFlag a*distalFlag b +
      (uniformFlag a+uniformFlag b)/2 -
      (uniformFlag a*distalFlag b+distalFlag a*uniformFlag b) -
      (2/3)*uniformFlag a*uniformFlag b := by
  have hlin : (∫ u in (0:ℝ)..1, 1-u) = 1/2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun u : ℝ => u)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
    norm_num [integral_const, integral_id]
  have hquad : (∫ u in (0:ℝ)..1, u^2-u+1/2) = 1/3 := by
    rw [intervalIntegral.integral_add (f := fun u : ℝ => u^2-u) (g := fun _ : ℝ => 1/2)
      (((continuous_id.pow 2).sub continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_sub (f := fun u : ℝ => u^2) (g := fun u : ℝ => u)
      ((continuous_id.pow 2).intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
    norm_num [integral_const, integral_id, integral_pow]
  rw [← integral_innerFormula]
  cases a <;> cases b <;>
    norm_num [innerFormula, distalFlag, uniformFlag, integral_const, integral_id, hlin, hquad]

end ContinuousEDPL
