module

public import ClockJC.Core

@[expose] public section

namespace ClockJC

noncomputable section

open Set
open scoped BigOperators

private def slope (x : ℝ) : Fin 4 → ℝ :=
  ![6*x*(1+x), -2*x*(1+x), 2*x*(1-x), -2*x*(1-x)]

private theorem slope_nonzero (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 4) :
    slope x i ≠ 0 := by
  have hx0 := hx.1
  have hplus : 0 < 1+x := by positivity
  have hminus : 0 < 1-x := sub_pos.mpr hx.2
  fin_cases i <;> simp [slope, ne_of_gt hx0, ne_of_gt hplus, ne_of_gt hminus]

private theorem probability_affine (x y : ℝ) (i : Fin 4) :
    scaledProbability x y i = scaledProbability x 0 i + slope x i * y := by
  fin_cases i <;> simp [scaledProbability, slope] <;> ring

theorem fiber_strict_concavity (n : Weights) (hN : 0 < total n)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConcaveOn ℝ (Set.Icc 0 x) (logLikelihood n x) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro y hy z hz hyz a b ha hb hab
  have hpoint (i : Fin 4) :
      scaledProbability x (a*y+b*z) i =
        a * scaledProbability x y i + b * scaledProbability x z i := by
    rw [probability_affine x (a*y+b*z) i, probability_affine x y i, probability_affine x z i]
    nlinarith only [congrArg (fun t : ℝ => t * scaledProbability x 0 i) hab]
  have hdifferent (i : Fin 4) : scaledProbability x y i ≠ scaledProbability x z i := by
    rw [probability_affine x y i, probability_affine x z i]
    intro h
    exact hyz (mul_left_cancel₀ (slope_nonzero x hx i) (add_left_cancel h))
  have hstrict (i : Fin 4) :
      a * Real.log (scaledProbability x y i) + b * Real.log (scaledProbability x z i) <
        Real.log (scaledProbability x (a*y+b*z) i) := by
    rw [hpoint]
    exact strictConcaveOn_log_Ioi.2 (probability_positive x y hx hy i)
      (probability_positive x z hx hz i) (hdifferent i) ha hb hab
  obtain ⟨j, hj_univ, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun (i : Fin 4) _ => Nat.zero_le (n i)).mp hN
  simp only [smul_eq_mul, logLikelihood, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, hj_univ, ?_⟩
  · calc
      _ = (n i : ℝ) *
        (a * Real.log (scaledProbability x y i) + b * Real.log (scaledProbability x z i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hstrict i).le (by positivity)
  · calc
      _ = (n j : ℝ) *
        (a * Real.log (scaledProbability x y j) + b * Real.log (scaledProbability x z j)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (hstrict j) (by exact_mod_cast hj)

end

end ClockJC
