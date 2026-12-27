module
public import TreeProjection.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {V E I : Type}


structure Forward (P : Problem V E) (ok : V → Prop) (d : V → ℝ) : Prop where
  init : ok P.src → d P.src ≤ 0
  step : ∀ x y a, ok x → ok y → P.arc x y a → d y ≤ d x + cost P.edges a

structure Backward (P : Problem V E) (ok : V → Prop) (d : V → ℝ) : Prop where
  init : ok P.dst → d P.dst ≤ 0
  step : ∀ x y a, ok x → ok y → P.arc x y a → d x ≤ cost P.edges a + d y

def Outputs (P : Problem V E) (ok : V → Prop) (B : ℝ) (d r f : V → ℝ) :=
  (∀ v, ok v → d v + r v ≤ B → f v ≤ d v + r v) ∧
  (∀ v, f v ≤ B → ∃ b c, Route P ok P.src v b ∧ Route P ok v P.dst c ∧
    cost P.edges b + cost P.edges c = f v)

def Labels (Q : Problem V E) (pi : V → V) (x y : V) (a : E → ℝ) :=
  pi x = pi y ∨ ∃ b, Q.arc (pi x) (pi y) b ∧ ∀ e ∈ Q.edges, b e = a e

end TreeProjection
