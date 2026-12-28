module
public import CamusCollapse.Order
public import CamusCollapse.Channels
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusCollapse
open Finset Filter
open scoped Classical


theorem survival {I : Type} (P : Finset I) (h : P.Nonempty) (s : I → ℝ) (c : ℝ) :
    (∃ i ∈ P, c ≤ s i) ↔ c ≤ P.sup' h s := by
  exact (le_sup'_iff h).symm

theorem matchAccuracy (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    channel (high x) miscall ∧ (∑ i, high x i) = 17/25 ∧ correct (high x) = 107/125 := by
  unfold channel correct
  refine ⟨⟨?_,fun _ => by ring, ?_, ?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [high,harmHigh,trueLaw,miscall] <;> constructor <;> linarith
  · simp [Fin.sum_univ_succ,high,harmHigh,trueLaw]
    ring
  · constructor
    · intro i
      fin_cases i <;>
        norm_num [Fin.sum_univ_succ,estimated,high,harmHigh,trueLaw,miscall] <;> linarith
    · norm_num [Fin.sum_univ_succ,estimated,high,harmHigh,trueLaw,miscall]
      ring
  · norm_num [Fin.sum_univ_succ,high,harmHigh,trueLaw]
    ring
  · norm_num [Fin.sum_univ_succ,high,harmHigh,trueLaw]
    ring

theorem fullMass (x : ℝ) :
    full x = ![(1785 + 540*x)/3125, (3424 - 999*x)/12500, (1936 - 1161*x)/12500] := by
  funext i
  fin_cases i <;> norm_num [full,estimated,high,trueLaw,harmHigh,miscall,Fin.sum_univ_succ] <;> ring

theorem visible (v : Vector) (hv : 0 < v 1) (h₁ : v 1 < v 0) (h₂ : v 2 ≤ v 1)
    (h₃ : 0 ≤ v 2) (b : Prop) [Decidable b] (hb : b ↔ 3 * v 2 < v 1) :
    keepAlways v (outcome b) ∧ (better v (outcome b) ↔ b) := by
  have hn : ∀ i, 0 ≤ v i := by
    intro i
    fin_cases i <;> norm_num <;> linarith
  by_cases h : b
  · have he := hb.mp h
    rw [outcome, ite_eq_left h]
    constructor
    · apply (pair_iff _ _ (by norm_num) (by norm_num) hn).mpr
      unfold paired gap
      constructor <;> linarith
    · simp [better,h, hv]
  · have he := mt hb.mpr h
    rw [outcome, ite_eq_right h]
    constructor
    · apply (single_iff _ _ (by norm_num) (by norm_num) hn).mpr
      unfold single gap
      exact ⟨h₁, by linarith, by linarith, by linarith⟩
    · simp [better,h]

theorem phase (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    keepAlways (full x) (outcome (596/621 < x)) ∧
    (better (full x) (outcome (596/621 < x)) ↔ 596/621 < x) ∧
    keepAlways (high x) (outcome (x < 17/42)) ∧
    (better (high x) (outcome (x < 17/42)) ↔ x < 17/42) := by
  obtain ⟨ha,hb⟩ := visible (full x) (by rw [fullMass]; norm_num; linarith)
    (by rw [fullMass]; norm_num; linarith) (by rw [fullMass]; norm_num; linarith)
    (by rw [fullMass]; norm_num; linarith) (596/621 < x)
    (by rw [fullMass]; norm_num; constructor <;> intro <;> linarith)
  refine ⟨ha,hb,visible (high x) ?_ ?_ ?_ ?_ _ ?_⟩
  all_goals norm_num [high,harmHigh,trueLaw]
  all_goals first | linarith | constructor <;> intro <;> linarith

end CamusCollapse
