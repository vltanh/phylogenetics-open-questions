module

public import AnomalyScore.Defs
public import Ectoblob.Discussion.Variants
public import Ectoblob.Resolving.Observations

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A rooted quartet decision. The last argument is the third nonroot taxon. -/
abbrev Votes (X : Type*) := X → X → X → Bool

def remaining (r a : X) := (univ.erase r).erase a

def targets (r : X) (b : Votes X) (a y : X) :=
  (remaining r a).filter (fun z => y ≠ z ∧ b a y z)

/-- The candidate of outside size `k`, excluding the fixed root leaf. -/
def candidate (r : X) (b : Votes X) (a : X) (k : ℕ) :=
  insert a ((remaining r a).filter (fun y => k ≤ (targets r b a y).card))

def pool (r : X) (b : Votes X) :=
  (univ.erase r).biUnion fun a =>
    (range (Fintype.card X + 1)).image (fun k => candidate r b a k)

def Passes (r : X) (b : Votes X) (A : Finset X) : Prop :=
  A.Nonempty ∧ r ∉ A ∧
    ∀ a ∈ A, ∀ y ∈ A, y ≠ a → ∀ z ∈ Aᶜ.erase r, b a y z = true

instance (r : X) (b : Votes X) (A : Finset X) : Decidable (Passes r b A) := by
  unfold Passes
  infer_instance

def clusters (r : X) (b : Votes X) :=
  insert univ (insert {r} ((pool r b).filter (Passes r b)))

def scan (r : X) (b : Votes X) := unroot (clusters r b)

def Exclusive (b : Votes X) : Prop :=
  ∀ a y z, b a y z = true → b a z y ≠ true

noncomputable section
open scoped Classical

def Winner (w : QuartetTree X → ℝ) (s : QuartetTree X) : Prop :=
  ∀ t ∈ s.alternatives, w t < w s

def square (p : QuartetTree X → ℝ) (s : QuartetTree X) :=
  centeredSquare (p s)

def Predicts (S : QuartetTree X → Prop) : Prop :=
  ∀ s, S s → ∀ t ∈ s.alternatives, ¬ S t

def ballots (r : X) (S : QuartetTree X → Prop) : Votes X := fun a y z =>
  if h : ({a,y,r,z} : Finset X).card = 4 then decide (S (quartetTree a y r z h)) else false

def start (r : X) (p : QuartetTree X → ℝ) :=
  scan r (ballots r (Winner (square p)))

def revealed (p : QuartetTree X → ℝ) (s : QuartetTree X) : Prop :=
  LineNull p s ∧ Winner (square p) s

def fit (r : X) (p : QuartetTree X → ℝ) :=
  scan r (ballots r (revealed p))

def plugin {m : ℕ} (ω : Fin m → BinaryGeneTree X) (s : QuartetTree X) :=
  quartetCount Subtype.val ω s / (m : ℝ)

def estimate {m : ℕ} (r : X) (o : ECToBlobOptions) (ω : Fin m → BinaryGeneTree X) :=
  ectoblobLine o (alphaSeq m) (betaSeq m) (quartetCount Subtype.val ω) (start r (plugin ω))

def Optimal (p : QuartetTree X → ℝ) (T : Finset (Finset X)) : Prop :=
  IsUnrootedTree T ∧ ∀ T', IsUnrootedTree T' →
    quartetSupport (square p) T' ≤ quartetSupport (square p) T

end

end AnomalyScore
