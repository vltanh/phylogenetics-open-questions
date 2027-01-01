module

public import CriticalCensus.Moments
public import CriticalCensus.Noise

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem variance_recursion {d b : ℕ} {M : Channel (d+1)} (hb : 2 ≤ b)
    (hM : Stochastic M) (π : Vec (d+1)) (h : ℕ) (u : Vec d) (i : Fin (d+1)) :
    let m := fun j => forest b M h [j] (fun ys => dotProduct u (centered b π h ys))
    variance (forest b M) b π (h+1) u i =
      (∑ j, M i j * variance (forest b M) b π h u j) +
        ∑ j, M i j * (m j - M.mulVec m i)^2 := by
  intro m
  let g (k : ℕ) (ys : Level (d+1)) := ∑ a : Fin d,
    u a * (((counts ys a.castSucc : ℝ) - (k : ℝ) * (b : ℝ)^h * π a.castSucc) /
      (Real.sqrt b)^h)
  have hzero : g 0 [] = 0 := by simp [g, counts]
  have hadd (k : ℕ) (xs ys : Level (d+1)) : g (k+1) (xs ++ ys) = g 1 xs + g k ys := by
    unfold g
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [counts_append, Pi.add_apply, Nat.cast_add, Nat.cast_one]
    ring
  have h1 : g 1 = fun ys => dotProduct u (centered b π h ys) := by
    simp [g, dotProduct, centered]
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : Real.sqrt b ≠ 0 := Real.sqrt_ne_zero'.mpr hb'
  have hscale : g b = fun ys => Real.sqrt b * dotProduct u (centered b π (h+1) ys) := by
    funext ys
    unfold g dotProduct centered
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pow_succ' (b : ℝ), pow_succ (Real.sqrt b), div_mul_eq_div_div,
      mul_left_comm (Real.sqrt b) (u a), mul_div_cancel₀ _ hr]
  have hm := replicate_moments hM b h i g hzero hadd b
  have hchildren : offspring b [i] = List.replicate b i := by simp [offspring]
  dsimp only at hm
  rw [← hchildren, ← forest, ← forest] at hm
  simp only [h1, hscale, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), forest_scale hM] at hm
  have hmean := congrArg (fun x : ℝ => x^2) hm.1
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hmean
  rw [row_variance hM]
  simp only [variance, mul_sub, Finset.sum_sub_distrib]
  apply mul_left_cancel₀ hb'.ne'
  rw [mul_sub, hm.2, hmean]
  simp only [Matrix.mulVec, dotProduct, m]
  ring

end CriticalCensus
