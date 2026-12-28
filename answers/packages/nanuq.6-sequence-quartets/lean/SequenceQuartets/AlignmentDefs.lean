module

public import SequenceQuartets.MatrixDefs
public import SequenceQuartets.SampleDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : I → ℕ} {w : I → ℝ} {v : ∀ i, Fin (n i) → ℝ}
variable {Z : ∀ i, Ω → Fin (n i) → X → A}

/-- Joint character table for a single pair at a site. -/
def tally (x y : A) : Matrix A A ℝ :=
  Matrix.of fun i j => if x = i ∧ y = j then 1 else 0

/-- Weighted joint frequencies in an aligned block. -/
def table {k : ℕ} (u : Fin k → ℝ) (B : Fin k → X → A) (a b : X) : Matrix A A ℝ :=
  ∑ j, u j • tally (B j a) (B j b)

def observations (v : ∀ i, Fin (n i) → ℝ) (Z : ∀ i, Ω → Fin (n i) → X → A)
    (i : I) (z : Ω) (a b : X) : Option (A × A) → ℝ :=
  feature (table (v i) (Z i z) a b)

/-- Independent blocks of aligned sequences with deterministic site and block weights. -/
structure Alignment (P : Measure Ω) (w : I → ℝ) (v : ∀ i, Fin (n i) → ℝ)
    (Z : ∀ i, Ω → Fin (n i) → X → A) (M : X → X → Matrix A A ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  nonnegSite : ∀ i j, 0 ≤ v i j
  siteMass : ∀ i, ∑ j, v i j = 1
  measured : ∀ i, Measurable (Z i)
  independent : iIndepFun Z P
  cells : ∀ a b x y, ∑ i, w i * (∫ z, table (v i) (Z i z) a b x y ∂P) = M a b x y

end SequenceQuartets
