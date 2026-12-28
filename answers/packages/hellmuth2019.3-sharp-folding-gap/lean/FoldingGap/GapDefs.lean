module

public import FoldingGap.CombDefs
public import FoldingGap.MultiDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {I S V : Type}

def Optimal (m : Mode) (c : Costs → ℝ) (T : Gene I S) [Fintype V] (N : Graph V S) :=
  Admits m T N ∧
    ∀ (W : Type) [Fintype W] (M : Graph W S), Admits m T M → c (costs N) ≤ c (costs M)

def Necessary (m : Mode) (T : Gene I S) :=
  ∀ (W : Type) [Fintype W] (M : Graph W S), Admits m T M → 1 ≤ hybrids M

def Admissible (m : Mode) (b : Span) [Fintype I] [Fintype S] (T : Gene I S) :=
  T.Good ∧ T.well ∧ Fintype.card S = b.s ∧ T.genes = b.g ∧ (b.pos = true ↔ Necessary m T)

def penalties (m : Mode) (b : Span) (c : Costs → ℝ) (compare : ℝ → ℝ → ℝ) : Set ℝ :=
  {x | ∃ (S I V : Type) (_ : Fintype S) (_ : Fintype I) (_ : Fintype V)
       (T : Gene I S) (N : Graph V S), Admissible m b T ∧ Optimal m c T N ∧
       compare (c (costs T.network)) (c (costs N)) = x}

end FoldingGap
