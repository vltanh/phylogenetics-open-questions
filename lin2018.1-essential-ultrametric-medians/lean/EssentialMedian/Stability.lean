module

public import EssentialMedian.Gap

import Mathlib.Tactic.Linarith

@[expose] public section

/-! A stability consequence of the global objective gap. -/
namespace EssentialMedian
variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

lemma cost_perturbation (v w : I → E → ℝ) (x : E → ℝ) :
    cost v x ≤ cost w x + ∑ i, tropicalDist (v i) (w i) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
    dist_triangle x (w i) (v i))
  simp only [Finset.sum_add_distrib] at h
  have he : ∀ i, tropicalDist (w i) (v i) = tropicalDist (v i) (w i) :=
    fun i => dist_symm _ _
  simp_rw [he] at h
  exact h

/-- Approximate minimizers of a perturbed sample remain close to the prescribed center. -/
theorem median_stability (u x : E → ℝ) (label : E → I)
    (hs : Function.Surjective label) (hcard : 3 ≤ Fintype.card I)
    {ε : ℝ} (hε : 0 ≤ ε) (w : I → E → ℝ) (η : ℝ)
    (hx : cost w x ≤ cost w u + η) :
    tropicalDist x u ≤ η + 2 * ∑ i, tropicalDist (blockSample u label ε i) (w i) := by
  have h₁ := cost_perturbation (blockSample u label ε) w x
  have h₂ := cost_perturbation w (blockSample u label ε) u
  have hsum : (∑ i, tropicalDist (w i) (blockSample u label ε i)) =
      ∑ i, tropicalDist (blockSample u label ε i) (w i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact dist_symm _ _
  rw [hsum, center_cost u label hs hcard hε] at h₂
  have hg := partition_gap u x label hs hcard ε
  linarith

end EssentialMedian
