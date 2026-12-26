import ContinuousEDPL.Integral

open scoped BigOperators
open intervalIntegral
namespace ContinuousEDPL

variable {E I : Type*} [Fintype E] [Fintype I]

lemma splitDistance_integral (length : E → ℝ) (shape : E → I → Shape) (i j : I) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, splitDistance length shape i j u v) =
      ∑ e, length e * pairIntegral (shape e i) (shape e j) := by
  calc
    _ = ∫ u in (0:ℝ)..1, ∑ e, length e * innerFormula (shape e i) (shape e j) u := by
      apply integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hu
      change (∫ v in (0:ℝ)..1, ∑ e, length e *
        |coord (shape e i) u - coord (shape e j) v|) =
          ∑ e, length e * innerFormula (shape e i) (shape e j) u
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro e he
        change (∫ v in (0:ℝ)..1, length e *
          |coord (shape e i) u - coord (shape e j) v|) =
            length e * innerFormula (shape e i) (shape e j) u
        rw [integral_const_mul, integral_coord _ _ u hu]
      · intro e he
        exact (continuous_const.mul
          ((continuous_const.sub (coord_continuous (shape e j))).abs)).intervalIntegrable _ _
    _ = ∑ e, length e * pairIntegral (shape e i) (shape e j) := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, integral_innerFormula]
      · intro e he
        exact (continuous_const.mul (innerFormula_continuous (shape e i) (shape e j))).intervalIntegrable _ _

lemma weighted_separable (w f g : I → ℝ) :
    (∑ i, ∑ j, (w i*f i)*(w j*g j)) = (∑ i, w i*f i)*(∑ j, w j*g j) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]

lemma mixture_contribution (shape : I → Shape) (w : I → ℝ) (hw : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i*w j*pairIntegral (shape i) (shape j)) =
      contribution (distalMass shape w) (uniformMass shape w) := by
  have ht (i j : I) : w i*w j*pairIntegral (shape i) (shape j) =
      (w i*distalFlag (shape i))*w j + w i*(w j*distalFlag (shape j)) -
      2*((w i*distalFlag (shape i))*(w j*distalFlag (shape j))) +
      (1/2)*((w i*uniformFlag (shape i))*w j) + (1/2)*(w i*(w j*uniformFlag (shape j))) -
      (w i*uniformFlag (shape i))*(w j*distalFlag (shape j)) -
      (w i*distalFlag (shape i))*(w j*uniformFlag (shape j)) -
      (2/3)*((w i*uniformFlag (shape i))*(w j*uniformFlag (shape j))) := by
    rw [pairIntegral_formula]
    ring
  simp_rw [ht]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  unfold contribution distalMass uniformMass
  rw [hw]
  ring

/-- Exact integrated EDPL numerator for every finite cut-coordinate mixture. -/
theorem expectedDistance_formula (length : E → ℝ) (shape : E → I → Shape)
    (w : I → ℝ) (hw : ∑ i, w i = 1) :
    expectedDistance length shape w =
      ∑ e, length e * contribution (distalMass (shape e) w) (uniformMass (shape e) w) := by
  unfold expectedDistance
  simp_rw [splitDistance_integral, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ e, ∑ j, w i*w j*(length e*pairIntegral (shape e i) (shape e j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ e, ∑ i, ∑ j, w i*w j*(length e*pairIntegral (shape e i) (shape e j)) := by
      rw [Finset.sum_comm]
    _ = ∑ e, length e * (∑ i, ∑ j, w i*w j*pairIntegral (shape e i) (shape e j)) := by
      apply Finset.sum_congr rfl
      intro e he
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by simp_rw [mixture_contribution _ w hw]

lemma pairIntegral_midpoint (a b : Shape) :
    pairIntegral a b = |coord a (1/2)-coord b (1/2)| + uniformFlag a*uniformFlag b/3 := by
  rw [pairIntegral_formula]
  cases a <;> cases b <;> norm_num [coord, distalFlag, uniformFlag]

/-- The exact information discarded by midpoint representatives. -/
theorem midpoint_correction (length : E → ℝ) (shape : E → I → Shape) (w : I → ℝ) :
    expectedDistance length shape w = midpointDistance length shape w +
      (1/3)*∑ e, length e*(uniformMass (shape e) w)^2 := by
  unfold expectedDistance midpointDistance
  simp_rw [splitDistance_integral, pairIntegral_midpoint, mul_add,
    Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ i, ∑ e, ∑ j, w i*w j*(length e*(uniformFlag (shape e i)*uniformFlag (shape e j)/3)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ e, ∑ i, ∑ j, w i*w j*(length e*(uniformFlag (shape e i)*uniformFlag (shape e j)/3)) := by
      rw [Finset.sum_comm]
    _ = ∑ e, (1/3)*length e*(∑ i, ∑ j,
        (w i*uniformFlag (shape e i))*(w j*uniformFlag (shape e j))) := by
      apply Finset.sum_congr rfl
      intro e he
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp_rw [weighted_separable]
      unfold uniformMass
      apply Finset.sum_congr rfl
      intro e he
      ring

/-- Each edge contribution is nonnegative for feasible masses. -/
theorem contribution_nonnegative (b m : ℝ) (hb : 0≤b) (hm : 0≤m) (ht : b+m≤1) :
    0≤contribution b m := by
  have h : 0≤1-b-m := by linarith
  have h1 := mul_nonneg hb h
  have h2 := mul_nonneg hm h
  have h3 := mul_nonneg hm hb
  have h4 := sq_nonneg m
  unfold contribution
  nlinarith

/-- Midpoint error is bounded by one third of the largest elementary segment length,
provided no component varies along more than one elementary segment. -/
theorem midpoint_error_bound (length : E → ℝ) (shape : E → I → Shape) (w : I → ℝ)
    (h : ℝ) (hh : 0≤h) (hl : ∀ e, 0≤length e ∧ length e≤h)
    (hm : ∀ e, 0≤uniformMass (shape e) w)
    (ht : ∑ e, uniformMass (shape e) w ≤ 1) :
    0 ≤ expectedDistance length shape w - midpointDistance length shape w ∧
    expectedDistance length shape w - midpointDistance length shape w ≤ h/3 := by
  rw [midpoint_correction]
  have hsum : (∑ e, length e*(uniformMass (shape e) w)^2) ≤ h := by
    calc
      _ ≤ ∑ e, h*uniformMass (shape e) w := by
        apply Finset.sum_le_sum
        intro e he
        have he1 : uniformMass (shape e) w ≤ 1 :=
          le_trans (Finset.single_le_sum (fun k _ => hm k) he) ht
        have he2 : (uniformMass (shape e) w)^2 ≤ uniformMass (shape e) w := by
          nlinarith [hm e]
        exact le_trans (mul_le_mul_of_nonneg_right (hl e).2 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left he2 hh)
      _ ≤ h*1 := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ht hh
      _ = h := mul_one h
  have hnonneg : 0 ≤ ∑ e, length e*(uniformMass (shape e) w)^2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hl e).1 (sq_nonneg _)
  constructor <;> linarith

/-- Normalized version of the sharp error bound, with positive tree length. -/
theorem normalized_error_bound (length : E → ℝ) (shape : E → I → Shape) (w : I → ℝ)
    (h L : ℝ) (hh : 0≤h) (hL : 0<L) (hl : ∀ e, 0≤length e ∧ length e≤h)
    (hm : ∀ e, 0≤uniformMass (shape e) w)
    (ht : ∑ e, uniformMass (shape e) w ≤ 1) :
    0 ≤ expectedDistance length shape w/L - midpointDistance length shape w/L ∧
    expectedDistance length shape w/L - midpointDistance length shape w/L ≤ h/(3*L) := by
  have hb := midpoint_error_bound length shape w h hh hl hm ht
  constructor
  · rw [← sub_div]
    exact div_nonneg hb.1 (le_of_lt hL)
  · rw [← sub_div]
    calc
      _ ≤ (h/3)/L := div_le_div_of_nonneg_right hb.2 (le_of_lt hL)
      _ = h/(3*L) := by rw [div_div]

/-- A single occupied segment attains the bound; its midpoint summary has zero uncertainty. -/
theorem single_segment_exact (length : ℝ) :
    expectedDistance (fun _ : Unit => length) (fun (_ : Unit) (_ : Unit) => Shape.uniform)
        (fun _ : Unit => (1:ℝ)) = length/3 ∧
    midpointDistance (fun _ : Unit => length) (fun (_ : Unit) (_ : Unit) => Shape.uniform)
        (fun _ : Unit => (1:ℝ)) = 0 := by
  constructor
  · rw [expectedDistance_formula _ _ _ (by simp)]
    norm_num [distalMass, uniformMass, distalFlag, uniformFlag, contribution] <;> ring
  · simp [midpointDistance, splitDistance, coord]

end ContinuousEDPL
