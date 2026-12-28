module

public import ReconciliationUncertainty.Defs

@[expose] public noncomputable section

namespace ReconciliationUncertainty

def posteriorSplit {α : Type} [DecidableEq α] (p : Finset α → Finset α → ℝ)
    (u I : Finset α → ℝ) (A B : Finset α) : ℝ :=
  u (A ∪ B) * p A B * I A * I B / I (A ∪ B)

def splitProduct {α : Type} [DecidableEq α] (p : Finset α → Finset α → ℝ) (G : Tree α) : ℝ :=
  ((localSplits G).map fun e => p e.1 e.2).prod

def callMass (observed : Bool) (rate : ℝ) : ℝ :=
  if observed then rate else 1 - rate

def callWeight {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ) (C : Finset α) : ℝ :=
  ∏ i ∈ panel, if test i = C then
    callMass (observed i) (s i) / callMass (observed i) (f i) else 1

def callLikelihood {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ) (G : Tree α) : ℝ :=
  ∏ i ∈ panel, callMass (observed i) (if test i ∈ clades G then s i else f i)

def absentLikelihood {ι : Type} (panel : Finset ι) (observed : ι → Bool) (f : ι → ℝ) : ℝ :=
  ∏ i ∈ panel, callMass (observed i) (f i)

end ReconciliationUncertainty
