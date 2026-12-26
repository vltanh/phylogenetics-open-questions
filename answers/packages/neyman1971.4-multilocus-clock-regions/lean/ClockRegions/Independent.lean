module
public import ClockRegions.Experiment
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]

def products (A : ∀ i, Family (D i)) : Set ((∀ i, D i) → ℝ) :=
  {p | ∃ q : ∀ i, D i → ℝ, (∀ i, q i ∈ (A i).laws) ∧
    p = fun x => ∏ i, q i (x i)}

end ClockRegions
