module
public import CalibratedInduced.Finite
public import CalibratedInduced.JC
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CalibratedInduced
open Finset Filter
open scoped Classical

theorem quartet_coverage {Mask : Type*} [Fintype Mask]
    (a t : Mask → ℝ) (p w common signal : Mask → Quartet → ℝ)
    (truth call : Mask → Quartet) (ha : ∀ s, 0 < a s) (ht : ∀ s, 0 < t s)
    (hsym : ∀ s i j, common s i = common s j)
    (hmix : ∀ s r, p s r * w s r = common s r + t s * signal s r)
    (hgap : ∀ s r, r ≠ truth s → signal s r < signal s (truth s)) :
    let value := fun pred : Mask → Quartet => ∑ s, a s * quartetScore (p s) (w s) (pred s)
    value truth ≤ value call ∧ (value truth = value call ↔ truth = call) := by
  intro value
  have aux (s : Mask) (hs : call s ≠ truth s) :
      a s * quartetScore (p s) (w s) (truth s) < a s * quartetScore (p s) (w s) (call s) :=
    mul_lt_mul_of_pos_left
      (quartet_mixture _ _ _ _ _ _ (ht s) (hsym s) (hmix s) (hgap s) _ hs) (ha s)
  by_cases h : truth = call
  · simp [h]
  have strict : value truth < value call := by
    refine sum_lt_sum ?_ ?_
    · intro s _
      by_cases hh : call s = truth s
      · rw [hh]
      · exact (aux s hh).le
    · obtain ⟨s,hs⟩ := Function.ne_iff.mp h
      exact ⟨s,mem_univ s,aux s (Ne.symm hs)⟩
  exact ⟨strict.le,iff_of_false strict.ne h⟩

theorem estimated_quartet_risk {Ω Candidate : Type*} [Fintype Ω] [Fintype Candidate]
    (law : Ω → ℝ) (hlaw : isLaw law) (score : Candidate → Ω → ℝ)
    (truth : Candidate) (L : ℕ) (Γ : ℝ) (hΓ : 0 < Γ)
    (hbound : ∀ c ω, |score c ω - score truth ω| ≤ 1/2)
    (hgap : ∀ c, c ≠ truth → Γ ≤ ∑ ω, law ω * (score c ω - score truth ω)) :
    errorMass law score truth L ≤
      ((Fintype.card Candidate : ℝ)-1) * Real.exp (-2 * L * Γ^2) := by
  have he := finite_sample law hlaw score truth L Γ (1/2) hΓ (by norm_num) hbound hgap
  rwa [show -(L : ℝ)*Γ^2/(2*(1/2:ℝ)^2) = -2 * L * Γ^2 by ring] at he

end CalibratedInduced
