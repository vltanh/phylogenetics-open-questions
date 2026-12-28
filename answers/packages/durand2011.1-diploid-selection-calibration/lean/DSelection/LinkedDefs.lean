module

public import DSelection.ProcessDefs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace DSelection

def linkedGenome (i : Fin 4) (j : Fin 3) : Bool :=
  if j = 0 then decide (i = 1 ∨ i = 3)
  else if j = 1 then decide (i = 2 ∨ i = 3)
  else decide (i = 0 ∨ i = 3)

def linkedBase (i : Fin 4) : ℝ := if i = 0 then 5/8 else 1/8

def breeding (x : Fin 3 → Bool) : ℝ :=
  (9 * (if x 0 then (1:ℝ) else 0) + 9 * (if x 1 then (1:ℝ) else 0)
    + 26 * (if x 2 then (1:ℝ) else 0) - 24) / 10

def viability (e : ℝ) (x y : Fin 3 → Bool) : ℝ := 1 + e * breeding x + e * breeding y

def linkedViability (e : ℝ) (x y : Fin 4) := viability e (linkedGenome x) (linkedGenome y)

def linkedFitness (e : ℝ) (i : Fin 4) := 1 + e * breeding (linkedGenome i)

def linkedLaw (e : ℝ) (i : Fin 4) := linkedBase i * linkedFitness e i

def linkedMask (b : Bool) (i : Fin 3) : Bool := if i = 2 then b else true

def linkedPay (e r : ℝ) (f : PatternCounts → ℝ) : ℝ :=
  (1-r) * paired linkedBase (linkedLaw e) (fun x y =>
    f (patterns (linkedGenome x) (linkedGenome y) (linkedMask false))) +
  r * paired linkedBase (linkedLaw e) (fun x y =>
    f (patterns (linkedGenome x) (linkedGenome y) (linkedMask true)))

def linkedPopulation (e r : ℝ) : ℝ :=
  linkedPay e r (fun c => (c.1 : ℝ) - c.2) / linkedPay e r (fun c => (c.1 : ℝ) + c.2)

def linkedMean (e r : ℝ) : ℝ := linkedPay e r ratioPayoff / linkedPay e r observed

end DSelection
