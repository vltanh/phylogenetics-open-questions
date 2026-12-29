module

public import AnomalyScore.ObjectiveDefs

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

open scoped Classical

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]


def ValidStart (T : Finset (Finset X)) {m : ℕ} (ω : Fin m → BinaryGeneTree X) : Prop :=
  (∀ r, IsResolutionOf (start r (plugin ω)) T) ∧
  ∀ U, Near (square (plugin ω)) 0 U ∨ Near (unbiased ω) 0 U → IsResolutionOf U T

def TestsCorrect (T : Finset (Finset X)) {m : ℕ} (ω : Fin m → BinaryGeneTree X) : Prop :=
  ∀ o : ECToBlobOptions, ∀ U, IsResolutionOf U T →
    ectoblobLine o (alphaSeq m) (betaSeq m) (quartetCount Subtype.val ω) U = T

def Good (T : Finset (Finset X)) {m : ℕ} (ω : Fin m → BinaryGeneTree X) : Prop :=
  ValidStart T ω ∧ TestsCorrect T ω

end AnomalyScore
