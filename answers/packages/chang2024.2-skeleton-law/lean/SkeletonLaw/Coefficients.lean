module
public import SkeletonLaw.Transform
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

theorem coefficients (w : ℕ → ℕ → ℝ) (A B : ℝ) (hB : 0 ≤ B)
    (pos : ∀ n i, 0 ≤ w n i)
    (conv : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      Tendsto (fun n => series (w n) (n-1) v) atTop (𝓝 (mg A B v))) (k : ℕ) :
    Tendsto (fun n => w n k) atTop (𝓝 (target A B k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [Metric.tendsto_nhds]
    intro ε he
    let K := exp (-A) * B^(k+1) * ((k+1).succ / (((k+1).factorial:ℝ) * (k+1:ℕ)))
    let U := mg A B 1 + 1
    have g : 0 < U := by unfold U mg; positivity
    have kp : 0 ≤ K := by unfold K; positivity
    let v := min (1/(1+B)) (ε/(2*(U+K)))
    have l : 0 < v := by unfold v; positivity
    have u : v ≤ 1/(1+B) := min_le_left _ _
    have r : v*(1+B) ≤ 1 := (le_div_iff₀ (by positivity)).mp u
    have q : v ≤ 1 := by nlinarith
    have z : v * (2*(U+K)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have d := targetBound A B v k hB l (by nlinarith)
    have small : Tendsto (fun n => ∑ i ∈ range k, w n i * v^i) atTop
        (𝓝 (∑ i ∈ range k, target A B i * v^i)) := by
      exact tendsto_finsetSum _ (fun i hi => (ih i (mem_range.mp hi)).mul_const _)
    have t := ((conv v l.le q).sub small).div_const (v^k)
    have b : ∀ᶠ n in atTop, series (w n) (n-1) 1 < U :=
      (conv 1 zero_le_one le_rfl).eventually (gt_mem_nhds (by unfold U; linarith))
    filter_upwards [b, eventually_ge_atTop (k+1),
      Metric.tendsto_nhds.mp t (ε/2) (by positivity)] with n h hn ht
    rw [Real.dist_eq] at ht ⊢
    let X := (series (w n) (n-1) v - ∑ i ∈ range k, w n i * v^i) / v^k
    let Y := (mg A B v - ∑ i ∈ range k, target A B i * v^i) / v^k
    have h₁ : |w n k - X| ≤ v * U := by
      rw [abs_sub_comm]
      exact (recovery (w n) _ _ _ l q (fun i _ => pos n i)
        (show k ≤ n-1 by omega)).trans (mul_le_mul_of_nonneg_left h.le l.le)
    have h₂ : |X - Y| < ε/2 := ht
    have h₃ : |Y - target A B k| ≤ K * v := d
    linarith [abs_sub_le (w n k) X (target A B k), abs_sub_le X Y (target A B k)]

end SkeletonLaw
