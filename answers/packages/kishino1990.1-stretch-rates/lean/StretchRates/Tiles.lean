module
public import StretchRates.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I : Type}

def factor (ρ : ℝ) (F : ℕ → ℕ → I → ℝ) (i j : ℕ) (u : I) : ℝ :=
  (if i = 0 then ρ else 1-ρ) * F i j u

inductive Legal (ρ : ℝ) (F : ℕ → ℕ → I → ℝ) : ℕ → ℝ → Prop
  | empty : Legal ρ F 0 1
  | append {i j v} (u : I) (lt : i < j) (left : Legal ρ F i v) :
      Legal ρ F j (v * factor ρ F i j u)

def best (ρ : ℝ) (F : ℕ → ℕ → I → ℝ) (T : ℕ → ℝ) : Prop :=
  T 0 = 1 ∧ ∀ j, 0 < j → IsGreatest
    {v | ∃ i u, i < j ∧ v = T i * factor ρ F i j u} (T j)

def tiledScore (ρ : ℝ) (l : List ℝ) :=
  if l = [] then 1 else segProb ρ id l

end StretchRates
