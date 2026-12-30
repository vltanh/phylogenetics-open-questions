module

public import Discordance.PanelDefs

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance

variable {I K J : Type*}

def integratedCost (a : I → J → ℝ) (S : Finset I) : J → ℝ :=
  fun j => ∑ i ∈ S, a i j

/-- Summed hazards on a disjoint union of the two sets of interaction terms. -/
def allCosts (a : I → J → ℝ) (b : K → J → ℝ) :
    Finset I ⊕ Finset K → J → ℝ :=
  Sum.elim (integratedCost a) (integratedCost b)

abbrev Blocks (I K : Type*) := (Finset I ⊕ Finset K) → (Finset I ⊕ Finset K) → Prop

def realizes (a : I → J → ℝ) (b : K → J → ℝ) (R : Blocks I K) : Prop :=
  ∀ i k, R i k ↔ allCosts a b i = allCosts a b k

variable [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Linear equations in the conditional response tables at a proposed cost partition. -/
def balances (f : Finset I → ℝ) (g : Finset K → ℝ) (R : Blocks I K) : Prop :=
  ∀ i, (∑ S, if R (.inl S) i then contrast f S else 0) =
    (∑ S, if R (.inr S) i then contrast g S else 0)

variable [Fintype J]

def responseAt (a : I → J → ℝ) (f : Finset I → ℝ) (t : J → ℝ) : ℝ :=
  expected (fun i => Real.exp (-(∑ j, a i j * t j))) f

end Discordance
