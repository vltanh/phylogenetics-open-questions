module

public import AnomalyScore.StartDefs

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev CountTable (X : Type*) := X → X → X → X → ℕ

def together (m i j : ℕ) : Bool :=
  decide ((3 * i < m ∧ 3 * j < m) ∨ (m < 3 * i ∧ m < 3 * j))

def countVotes (r : X) (m : ℕ) (c : CountTable X) : Votes X := fun a y z =>
  decide (({a,y,r,z} : Finset X).card = 4) && together m (c a z r y) (c a r y z)

def countStart (r : X) (m : ℕ) (c : CountTable X) := scan r (countVotes r m c)

def Encodes (m : ℕ) (c : CountTable X) (p : QuartetTree X → ℝ) : Prop :=
  ∀ a b d e : X, ∀ h : ({a,b,d,e} : Finset X).card = 4,
    (c a b d e : ℝ) / m = p (quartetTree a b d e h)

end AnomalyScore
