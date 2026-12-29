module

public import AnomalyScore.StartDefs

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

open scoped Classical

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable section

/-- A tolerance for the optimum of a global table over binary competitors. -/
def Near (w : QuartetTree X → ℝ) (η : ℝ) (T : Finset (Finset X)) : Prop :=
  IsUnrootedTree T ∧ ∀ U, IsBinaryTree U → quartetSupport w U ≤ quartetSupport w T + η

def discount (T : Finset (Finset X)) (w : QuartetTree X → ℝ) (δ : ℝ)
    (s : QuartetTree X) :=
  if Displays T s then w s - δ else w s

def commonVotes (R T : Finset (Finset X)) :=
  univ.filter (fun s : QuartetTree X => Displays R s ∧ Displays T s)

def Separation (R : Finset (Finset X)) (w : QuartetTree X → ℝ) (δ : ℝ) : Prop :=
  ∀ s : QuartetTree X, Displays R s → ∀ t ∈ s.alternatives, w t + δ < w s

def SourceGap (T : Finset (Finset X)) (p : QuartetTree X → ℝ) (γ : ℝ) : Prop :=
  ∀ s : QuartetTree X, Displays T s → ∀ t ∈ s.alternatives, γ ≤ |p s - p t|

def unbiased {m : ℕ} (ω : Fin m → BinaryGeneTree X) (s : QuartetTree X) :=
  unbiasedCountScore (m : ℝ) (quartetCount Subtype.val ω s)

end

end AnomalyScore
