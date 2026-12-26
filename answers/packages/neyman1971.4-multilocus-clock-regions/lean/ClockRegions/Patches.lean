module
public import ClockRegions.Experiment
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {I : Type} [Fintype I]
variable {X : Type} [Fintype X]

omit [Fintype I] [Fintype X] in
def compatible (far : I → I → Prop) (keep : I → X → Prop) :=
  ∀ i j, far i j → ∀ x, keep i x → ¬ keep j x

def admits (A : I → Family X) (far : I → I → Prop) (ε : ℝ) :=
  ∃ keep : I → X → Prop, compatible far keep ∧
    ∀ i, ∀ p ∈ (A i).laws, eventMass p (fun x => ¬ keep i x) ≤ ε

def apart (A : I → Family X) (far : I → I → Prop) (r : ℝ) :=
  ∀ i j, far i j → AffBound (A i) (A j) r

def existsRegions (D : ℕ → Type) [∀ n, Fintype (D n)] (A : ∀ n, I → Family (D n))
    (far : I → I → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, admits (A n) far ε

def identifiable (D : ℕ → Type) [∀ n, Fintype (D n)] (A : ∀ n, I → Family (D n))
    (far : I → I → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, apart (A n) far ε

end ClockRegions
