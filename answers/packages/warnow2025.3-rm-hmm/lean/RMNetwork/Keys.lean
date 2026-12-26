module
public import RMNetwork.LogDet
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMLogDet
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical

def realizesShape (d : Fin 3 → ℝ) (s : Shape) : Prop :=
  match s with
  | .cherry i => (∀ j, i ≠ j → d i ≠ d j) ∧ ∀ j l, i ≠ j → i ≠ l → d j = d l
  | .fourCycle i => Function.Injective d ∧ ∀ j, i ≠ j → d i < d j

def lookupKey {n : ℕ} {Y : Type*} (rows : List ((Triple n → Shape) × Y))
    (v : Triple n → Option Shape) : Option Y :=
  ((rows.find? fun row => decide (∀ t, v t = some (row.1 t))).map Prod.snd)

end RMLogDet
