module

public import SequenceQuartets.SignalDefs
public import Mathlib.LinearAlgebra.Matrix.PosDef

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

/-- The primary channel is the probability of agreement. Other channels retain each ordered cell. -/
def feature (B : Matrix A A ℝ) : Option (A × A) → ℝ
  | none => B.trace
  | some (i,j) => B i j

def channels (M : X → X → Matrix A A ℝ) (a b : X) : Option (A × A) → ℝ := feature (M a b)

/-- For one displayed resolution the other two matrices coincide. -/
def singleMatrix (separate : Prop) (x y z : Matrix A A ℝ) : Prop :=
  y = z ∧ (separate → x ≠ y)

/-- For two displayed resolutions both differences from the missing one are positive semidefinite. -/
def doubleMatrix (separate : Prop) (x y z : Matrix A A ℝ) : Prop :=
  (y-x).PosSemidef ∧ (z-x).PosSemidef ∧ (separate → y ≠ x ∧ z ≠ x ∧ y ≠ z)

def MatrixLaw (N : RootedNetwork V E X) (M : X → X → Matrix A A ℝ) (separate : Prop) : Prop :=
  Fits N M (singleMatrix separate) (doubleMatrix separate)

/-- A cycle mixture whose displayed trees have respective positive semidefinite advantages U and V. -/
def cycleMix (x U V : Matrix A A ℝ) (γ : ℝ) : Prop :=
  doubleMatrix True x (x + γ • U) (x + (1-γ) • V)

end SequenceQuartets
