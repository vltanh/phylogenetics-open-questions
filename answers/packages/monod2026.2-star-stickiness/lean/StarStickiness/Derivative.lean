module

public import StarStickiness.Population
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory

variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]

theorem ray_bound (w : Finset E) {t : ℝ} (ht : 0 ≤ t) : Radius (ray w t) ≤ t := by
  apply radius_le
  intro e f
  unfold ray
  split_ifs <;> linarith

theorem quotient_bound (w : Finset E) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (y : E → ℝ) :
    ‖(squareAt (ray w t) y - Radius y ^ 2) / t‖ ≤ 2 * Radius y + 1 := by
  let r := Radius (fun e => ray w t e - y e)
  have hl : r ≤ Radius y + t := by
    unfold r
    linarith [radius_sub (ray w t) y,ray_bound w ht.le]
  have hu : Radius y ≤ r + t := by
    apply radius_le
    intro e f
    have h := diff_le (fun e => ray w t e - y e) f e
    change _ ≤ r at h
    linarith [h,(diff_le (ray w t) e f).trans (ray_bound w ht.le)]
  have hh : |r - Radius y| ≤ t := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp : 0 ≤ r + Radius y := add_nonneg (radius_nn _) (radius_nn _)
  change ‖(r ^ 2 - Radius y ^ 2) / t‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_iff₀ ht,sq_sub_sq,abs_mul,
    abs_of_nonneg hp]
  exact mul_le_mul (by linarith) hh (abs_nonneg _) (by linarith)

theorem quotient_limit (w : Finset E) (y : E → ℝ) :
    Tendsto (fun t : ℝ => (squareAt (ray w t) y - Radius y ^ 2) / t)
      (𝓝[>] 0) (𝓝 (2 * cutValue w y)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun t : ℝ => 2 * cutValue w y + t * RayDifference y w ^ 2)
      (𝓝[>] 0) (𝓝 (2 * cutValue w y)) := by
    simpa using (tendsto_const_nhds (x := 2 * cutValue w y) (f := 𝓝[>] (0 : ℝ))).add
      (ht.mul_const (RayDifference y w ^ 2))
  apply hl.congr'
  filter_upwards [small_positive,Proofs.ray_distance y w] with t h he
  rw [squareAt,he,eq_div_iff h.ne',cutValue]
  ring

theorem Proofs.population_derivative (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (w : Finset E) :
    Tendsto (fun t : ℝ => (PopulationLoss law (ray w t) - PopulationLoss law 0) / t)
      (𝓝[>] 0) (𝓝 (2 * expectedSlope law w)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun t y => (squareAt (ray w t) y - Radius y ^ 2) / t)
    (f := fun y => 2 * cutValue w y) (μ := law) (l := 𝓝[>] 0) (fun y => 2 * Radius y + 1)
    (Eventually.of_forall fun t => (((integral_square law h2 _).sub h2).div_const t).aestronglyMeasurable)
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0 : ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).mono
      fun t ht =>
      Eventually.of_forall (quotient_bound w ht.1 ht.2))
    (((integral_radius law h2).const_mul 2).add (integrable_const 1))
    (Eventually.of_forall (quotient_limit w))
  rw [integral_const_mul] at h
  apply h.congr'
  filter_upwards with t
  rw [integral_div,integral_sub (integral_square law h2 _) h2,population_zero]
  rfl

theorem population_local_necessary (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (w : Finset E)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, PopulationLoss law 0 ≤ PopulationLoss law (ray w t)) :
    0 ≤ expectedSlope law w := by
  suffices 0 ≤ 2 * expectedSlope law w by linarith
  apply ge_of_tendsto (Proofs.population_derivative law h2 w)
  filter_upwards [small_positive,h] with t ht he
  exact div_nonneg (sub_nonneg.mpr he) ht.le

end StarStickinessDraft
