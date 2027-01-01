module

public import CasterGTR.HiddenLaw
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # A positive four-state reversible example without a nontrivial lumping -/

@[expose] public noncomputable section
open Finset Phylogenetics CasterGTRStatement
namespace CasterGTR.Speed.Example

def modes : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,1,1,1; 3,-5,-3,4; 6,-5,4,-2; -6,-2,2,1]

def decays : Fin 4 → ℝ := ![0,40,115,100]

theorem positive (i : Fin 4) : 0 < composition i := by
  fin_cases i <;> norm_num [composition]

theorem unit_sum : ∑ i, composition i = 1 := by norm_num [Fin.sum_univ_four,composition]

theorem offdiag (i j : Fin 4) (h : i ≠ j) : 0 < exampleQ i j := by
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [exampleQ,entries]

/-- Paper `ex:positive`. -/
theorem valid : IsRateMatrix exampleQ := by
  constructor
  · exact fun i j h => (offdiag i j h).le
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_four,exampleQ,entries]

/-- Paper `ex:positive`. -/
theorem reversible : IsReversible composition exampleQ := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [exampleQ,entries,composition]

theorem eigen (i : Fin 4) : Repeated.Mode exampleQ (decays i) (modes i) := by
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleQ,entries,Fin.sum_univ_four,decays,modes]

/-- Paper `ex:positive`. -/
theorem distinct : Function.Injective decays := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [decays] at h

theorem independent : LinearIndependent ℝ modes := by
  apply Fintype.linearIndependent_iff.mpr
  intro u h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have h₃ := congrFun h 3
  simp [Fin.sum_univ_four,modes] at h₀ h₁ h₂ h₃
  intro i
  fin_cases i <;> simp only [Fin.reduceFinMk]
  · linear_combination (h₀ + 2*h₁ + 3*h₂ + 4*h₃)/10
  · linear_combination (3*h₀ - 10*h₁ - 9*h₂ + 16*h₃)/150
  · linear_combination (6*h₀ - 10*h₁ + 12*h₂ - 8*h₃)/150
  · linear_combination (-6*h₀ - 4*h₁ + 6*h₂ + 4*h₃)/60

def basis : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' modes independent
    (by rw [Module.finrank_fintype_fun_eq_card])

theorem basis_eq (i : Fin 4) : basis i = modes i := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' modes independent _) i

/-- Paper `ex:positive`. -/
theorem basis_modes (i : Fin 4) : Repeated.Mode exampleQ (decays i) (basis i) := by
  rw [basis_eq]
  exact eigen i

set_option maxHeartbeats 2000000 in
/-- Paper `ex:positive`. -/
theorem full : Full composition basis 0 := by
  intro a b c d ha hb hc hd
  fin_cases a <;> first | contradiction | fin_cases b
  all_goals first | contradiction | fin_cases c
  all_goals first | contradiction | fin_cases d
  all_goals first | contradiction | norm_num [basis_eq,composition,Fin.sum_univ_four,modes]

/-- Two different states have unequal total rates into every nonempty
set disjoint from them. They cannot be grouped into the same block of
a nontrivial strongly lumpable partition. Paper `ex:positive`. -/
theorem no_lumping (i j : Fin 4) (h : i ≠ j) (D : Finset (Fin 4))
    (hd : D.Nonempty) (hi : i ∉ D) (hj : j ∉ D) :
    ∑ a ∈ D, exampleQ i a ≠ ∑ a ∈ D, exampleQ j a := by
  have test : ∀ i j : Fin 4, i ≠ j → ∀ D ∈ (univ : Finset (Fin 4)).powerset,
      D.Nonempty → i ∉ D → j ∉ D →
      ∑ a ∈ D, entries i a ≠ ∑ a ∈ D, entries j a := by decide
  simpa [exampleQ, ← Int.cast_sum] using
    (show (↑(∑ a ∈ D, entries i a) : ℝ) ≠ ↑(∑ a ∈ D, entries j a) by
      exact_mod_cast test i j h D (mem_powerset.mpr (subset_univ D)) hd hi hj)

/-- Paper `ex:positive`. -/
theorem hidden {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    EqualLaws composition exampleQ ε := by
  exact equal_laws positive unit_sum valid reversible basis_modes distinct
    (z := 0) (by intro u; rw [basis_eq]; fin_cases u <;> rfl) rfl full he he'

end CasterGTR.Speed.Example
