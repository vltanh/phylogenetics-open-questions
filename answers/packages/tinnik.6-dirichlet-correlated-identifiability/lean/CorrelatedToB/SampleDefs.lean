module

public import CorrelatedToB.UrnDefs

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical

variable {V E X Γ : Type*} [Fintype X] [DecidableEq X] [Fintype Γ]

def Supported (N : RootedNetwork V E X) (p : QuartetTree X → ℝ) : Prop :=
  ∀ s, InducedCutSplit N s → 0 < p s

structure Levels (on : (m : ℕ) → Fin m → Finset X) (α : ℕ → ℝ) : Prop where
  positive : ∀ m, 0 < α m
  vanishes : Tendsto α atTop (𝓝 0)
  rate : ∀ q : Finset X, q.card = 4 →
    Tendsto (fun m => Real.log (α m) / (coverCount (on m) q : ℝ)) atTop (𝓝 0)

def Consistent (N : RootedNetwork V E X) (dist : Γ → ℝ) (sides : Γ → Finset (Finset X)) : Prop :=
  ∀ on, Tinnik.Covers on → ∀ α, Levels on α →
    ∀ β δ : ℝ, 0 < β → δ < 2 → ∀ M : TreeBuilder X, IsExactBuilder M →
      ∀ ml, IsMLSelection ml →
        Tendsto (fun m => iidProb dist m fun ω =>
          tinnik ml (α m) β δ M (quartetCountOn sides (on m) ω) = treeOfBlobs N) atTop (𝓝 1)

/-- A component selects a displayed tree directly or routes lineages in the coalescent. -/
inductive Mode (V : Type*)
  | display
  | coalescent (ρ : V → Set.Icc (0 : ℝ) 1)

abbrev Observation (N : RootedNetwork V E X) := N.ParentChoice ⊕ Finset (Finset X)

def observe [Fintype V] (N : RootedNetwork V E X) : Observation N → Finset (Finset X) :=
  Sum.elim N.displayedSides unroot

variable [Fintype V] [Fintype E]

def component (N : RootedNetwork V E X) (θ : MetricData E) : Mode V → Observation N → ℝ
  | .display => Sum.elim (N.choiceWeight θ) (fun _ => 0)
  | .coalescent ρ => Sum.elim (fun _ => 0) (localDist N θ (fun v => (ρ v).val))

def factors (N : RootedNetwork V E X) : Mode V → CF E X
  | .display => displaysCF N
  | .coalescent ρ => localCF N (fun v => (ρ v).val)

def panel {I : Type*} [Fintype I] (N : RootedNetwork V E X) (w : I → ℝ) (f : I → Mode V)
    (θ : MetricData E) (z : Observation N) : ℝ :=
  ∑ i, w i * component N θ (f i) z

def designLevel (on : (m : ℕ) → Fin m → Finset X) (m : ℕ) : ℝ :=
  Real.exp (-Real.sqrt m) + ∑ q : {q : Finset X // q.card = 4},
    Real.exp (-Real.sqrt (coverCount (on m) q.1))

end CorrelatedToB
