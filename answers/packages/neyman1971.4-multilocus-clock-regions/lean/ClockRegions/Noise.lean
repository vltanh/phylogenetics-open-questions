module
public import ClockRegions.Experiment
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X]

theorem perturbation (p q : X → ℝ) (hp : law p) (hq : law q) (d : ℝ) (hd : 0 ≤ d) :
    affinity (addNoise d p) (addNoise d q) ≤
    affinity p q + Fintype.card X * (2*d+d^2) := by
  have perturb (a : ℝ) (ha : 0 ≤ a) : Real.sqrt (a + d^2) ≤ Real.sqrt a + d := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, mul_nonneg (Real.sqrt_nonneg a) hd]
  have bound (u : X → ℝ) (hu : law u) (x : X) : Real.sqrt (u x) ≤ 1 := by
    have hx : u x ≤ ∑ y, u y := single_le_sum (fun y _ => hu.1 y) (mem_univ x)
    rw [hu.2] at hx
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hx⟩
  have total : (Fintype.card X : ℝ) * (2*d+d^2) = ∑ _x : X, (2*d+d^2) := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [total, affinity, affinity, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  refine (mul_le_mul (perturb _ (hp.1 x)) (perturb _ (hq.1 x))
    (Real.sqrt_nonneg _) (by positivity)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (bound p hp x) hd,
    mul_le_mul_of_nonneg_right (bound q hq x) hd]

theorem small_noise (ε : ℝ) (pos : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ Fintype.card X * (2*d+d^2) ≤ ε := by
  let n : ℝ := Fintype.card X
  have hn : 0 ≤ n := by unfold n; positivity
  have den : 0 < 3 * (n+1) := by positivity
  let d := min 1 (ε / (3 * (n+1)))
  have hd : 0 < d := lt_min one_pos (div_pos pos den)
  have cap : d * (3 * (n+1)) ≤ ε := (le_div_iff₀ den).mp (min_le_right _ _)
  refine ⟨d, hd, ?_⟩
  calc
    n * (2*d+d^2) ≤ n * (3*d) := by
      apply mul_le_mul_of_nonneg_left _ hn
      nlinarith [show d ≤ 1 from min_le_left _ _]
    _ ≤ ε := by nlinarith

end ClockRegions
