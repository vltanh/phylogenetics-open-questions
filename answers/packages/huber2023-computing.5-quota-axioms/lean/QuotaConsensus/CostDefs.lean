module

public import QuotaConsensus.Defs

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α : Type*} [DecidableEq α]

def missing (F : System α) : System α := complete F \ F

def groupOf (F : System α) (d : SP α) : System α :=
  F.filter fun a => a.2 ≠ ∅ ∧ stem a = d

def mixed (F T : System α) : System α :=
  T ∪ F.filter fun a => a.2 = ∅ ∨ stem a ∈ F ∨ stem a ∈ T

def cost (F G : System α) (add drop : SP α → ℝ) : ℝ :=
  (∑ a ∈ G \ F, add a) + ∑ a ∈ F \ G, drop a

def dropCost (F : System α) (drop : SP α → ℝ) (d : SP α) : ℝ :=
  ∑ a ∈ groupOf F d, drop a

def choices (F : System α) (add drop : SP α → ℝ) : System α :=
  (missing F).filter fun d => add d ≤ dropCost F drop d

def price (F : System α) (add drop : SP α → ℝ) : ℝ :=
  ∑ d ∈ missing F, min (add d) (dropCost F drop d)

def cheapest (F T : System α) (add drop : SP α → ℝ) : Prop :=
  T ⊆ missing F ∧ ∀ d ∈ missing F,
    (d ∈ T → add d ≤ dropCost F drop d) ∧ (d ∉ T → dropCost F drop d ≤ add d)

end QuotaConsensus
