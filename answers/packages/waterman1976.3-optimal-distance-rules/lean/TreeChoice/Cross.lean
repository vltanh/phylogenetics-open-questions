module
public import TreeChoice.Quartet
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

theorem advantage (z : ℝ) (hz : z ∈ Set.Icc (1/2:ℝ) 1) :
    0 < model 1 (1/2) (1/2) (-z) (-z) (1/2) ∧
      model 1 (1/2) (1/2) (-z) (-z) (1/2) < model 0 (1/2) (1/2) (-z) (-z) (1/2) := by
  norm_num [model,cherry]
  constructor <;> nlinarith [hz.1,hz.2,sq_nonneg (1-z)]

theorem second (z : ℝ) (k : ℕ) :
    winner z (evens k) 1 = winner z (evens k) 2 ∧
    winner z (odds k) 1 = winner z (odds k) 2 := by
  norm_num [winner,votes,model,evens,odds,cherry]
  constructor <;> ring

theorem smooth (k : ℕ) (i : Fin 3) : Continuous (fun z : ℝ => tiedScore k z i) := by
  fin_cases i <;> norm_num [tiedScore,winner,votes,model,evens,odds,cherry] <;> fun_prop

end TreeChoice
