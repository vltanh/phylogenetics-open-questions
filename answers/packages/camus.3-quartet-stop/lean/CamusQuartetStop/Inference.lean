module
public import CamusQuartetStop.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset Filter
open scoped Classical


def radius (m ℓ : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (2 / ℓ * Real.log (6 * m / α))

def observed {A : Type*} {ℓ : ℕ}
    (outside : Finset (A × Resolution)) (x : Fin ℓ → A → Resolution) (t : ℝ) :=
  outside.filter fun z => certifies x t z.1 z.2

def population {A : Type*} (outside : Finset (A × Resolution))
    (truth : A → Resolution → ℝ) :=
  outside.filter fun z => 0 < excess (truth z.1) z.2

def bracket {E A : Type*} [DecidableEq E] [DecidableEq A]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset (A × Resolution)) (R Y : Finset (A × Resolution))
    (low high : ℕ) : Prop :=
  (low : WithTop ℕ) ≤ coverBudget edges compatible gain R ∧
  coverBudget edges compatible gain R ≤ coverBudget edges compatible gain Y ∧
  coverBudget edges compatible gain Y ≤ high ∧
  (∀ k : ℕ, coverBudget edges compatible gain R ≤ k ↔
    scoreAt edges compatible gain R k = R.card)

def separated {A : Type*} (S : Finset (A × Bool)) : Prop :=
  Set.InjOn Prod.fst (S : Set (A × Bool))

end CamusQuartetStop
