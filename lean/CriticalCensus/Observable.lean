module

public import CriticalCensus.Moments

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def statistic {q : ℕ} (b n : ℕ) (u : Vec q) (c : Counts q) : ℝ :=
  (∑ a, u a * (c a:ℝ)) / (b:ℝ)^n

def second {q : ℕ} (b : ℕ) (M : Channel q) (u : Vec q) (n : ℕ) (i : Fin q) : ℝ :=
  law b M n i (fun c => (statistic b n u c)^2)

theorem statistic_moments {q b : ℕ} {M : Channel q} (hb : 2 ≤ b) (hM : Stochastic M)
    (u : Vec q) (n : ℕ) (i : Fin q) :
    law b M n i (statistic b n u) = (M^n).mulVec u i ∧
    (b:ℝ) * second b M u (n+1) i = (∑ j, M i j * second b M u n j) +
      ((b:ℝ)-1) * ((M^(n+1)).mulVec u i)^2 := by
  let g (_ : ℕ) (xs : Level q) := statistic b n u (counts xs)
  have hmean (j : Fin q) : forest b M n [j] (g 1) = (M^n).mulVec u j := by
    have hsum : g 1 = fun xs => ∑ a, u a * share b n a xs := by
      funext xs
      simp only [g, statistic, share, Finset.sum_div, mul_div_assoc]
    rw [hsum, forest_sum hM]
    simp only [forest_scale hM, fun a => (branch_moments hM hb a 0 n j).1]
    exact dotProduct_comm u ((M^n) j)
  refine ⟨hmean i, ?_⟩
  have hzero : g 0 [] = 0 := by simp [g, statistic, counts]
  have hadd (k : ℕ) (xs ys : Level q) : g (k+1) (xs ++ ys) = g 1 xs + g k ys := by
    simp only [g, statistic, counts_append, Pi.add_apply, Nat.cast_add,
      mul_add, Finset.sum_add_distrib, add_div]
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale : g b = fun xs => (b : ℝ) * statistic b (n+1) u (counts xs) := by
    funext xs
    unfold g statistic
    rw [pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ hb']
  have h := (replicate_moments hM b n i g hzero hadd b).2
  have hchildren : offspring b [i] = List.replicate b i := by simp [offspring]
  rw [← hchildren, ← forest] at h
  simp only [hmean, hscale, mul_pow, forest_scale hM] at h
  apply mul_left_cancel₀ hb'
  rw [← mul_assoc, ← pow_two, mul_add, ← mul_assoc, pow_succ' M, ← Matrix.mulVec_mulVec]
  exact h

end CriticalCensus
