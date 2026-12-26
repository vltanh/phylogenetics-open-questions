module

public import BlobLevels.Defs

@[expose] public noncomputable section

open Finset

namespace BlobLevels

abbrev Edges := Finset ℕ
abbrev Step := ℝ × Edges
abbrev Levels := ℝ × ℝ

/-- The last rejection moves the provisional late choice to the next row.
The initial provisional choice is the first post-star tree. -/
def pick (late : Bool) (α : ℝ) : List Step → Edges → Edges
  | [], fallback => fallback
  | z :: zs, fallback =>
    if late then pick late α zs (if z.1 < α then (zs.headD z).2 else fallback)
    else if z.1 < α then pick late α zs fallback else z.2

structure Scenario where
  edges : Edges
  star : ℕ → ℝ
  truth : Edges
  path : Edges → List Step
  mass : ℝ
  falseCost : ℝ
  missCost : ℝ

def Scenario.keep (s : Scenario) (β : ℝ) : Edges := s.edges.filter fun e => s.star e ≤ β

def Scenario.selection (s : Scenario) (late : Bool) (u : Levels) : Edges :=
  let active := s.keep u.2
  pick late u.1 (s.path active) active

def Scenario.loss (s : Scenario) (a : Edges) : ℝ :=
  s.falseCost * (a \ s.truth).card + s.missCost * (s.truth \ a).card

abbrev Band := Option (ℝ × ℝ)

def inside (b : Band) (x : ℝ) : Prop :=
  x ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ l r, b = some (l,r) → l ≤ x ∧ x ≤ r

def flipBand (b : Band) : Band := b.map fun p => (1-p.2,1-p.1)

structure Batch where
  data : List Scenario
  alpha : Band
  beta : Band
  weight : ℝ

def Batch.permits (b : Batch) (u : Levels) : Prop := inside b.alpha u.1 ∧ inside b.beta u.2

def Batch.risk (b : Batch) (late : Bool) (u : Levels) : ℝ :=
  b.weight * (b.data.map (fun s => s.mass * s.loss (s.selection late u))).sum

structure Axis where
  nodes : Finset ℝ
  nonempty : nodes.Nonempty
  interior : ∀ x ∈ nodes, x ∈ Set.Ioo (0:ℝ) 1

def Axis.floor (a : Axis) (x : ℝ) : ℝ :=
  if h : (a.nodes.filter (· ≤ x)).Nonempty then (a.nodes.filter (· ≤ x)).max' h
  else a.nodes.min' a.nonempty

def Axis.ends (a : Axis) (b : Band) : Prop :=
  ∀ l r, b = some (l,r) → l ∈ a.nodes ∧ r ∈ a.nodes

def Axis.has (a : Axis) (b : Band) (x : ℝ) : Prop :=
  x ∈ Set.Ioo (0:ℝ) 1 → x ∈ a.nodes ∧ (b = none → a.nodes.min' a.nonempty < x)

/-- Store the alpha axis as 1-alpha so both coordinates can round down. -/
structure Grid where
  comp : Axis
  beta : Axis

def Grid.states (g : Grid) : Finset Levels :=
  g.comp.nodes.image (fun x => 1-x) ×ˢ g.beta.nodes

def Grid.snap (g : Grid) (u : Levels) : Levels :=
  (1-g.comp.floor (1-u.1), g.beta.floor u.2)

def Grid.covers (g : Grid) (b : Batch) : Prop :=
  g.comp.ends (flipBand b.alpha) ∧ g.beta.ends b.beta ∧
  ∀ s ∈ b.data, (∀ e ∈ s.edges, g.beta.has b.beta (s.star e)) ∧
    ∀ y ∈ g.beta.nodes, inside b.beta y →
      ∀ z ∈ s.path (s.keep y), g.comp.has (flipBand b.alpha) (1-z.1)

/-- Reverse chronological batches. The next earlier state must dominate the
current lower bound in both coordinates. -/
inductive Schedule (late : Bool) : Levels → List Batch → List Levels → ℝ → Prop
  | nil (z : Levels) : Schedule late z [] [] 0
  | cons {z u : Levels} {b : Batch} {bs : List Batch} {us : List Levels} {r : ℝ}
      (hz : z ≤ u) (hu : b.permits u) (hs : Schedule late u bs us r) :
      Schedule late z (b :: bs) (u :: us) (b.risk late u + r)

open scoped Classical in
def allowed (g : Grid) (z : Levels) (b : Batch) : Finset Levels :=
  g.states.filter fun u => z ≤ u ∧ b.permits u

def optimal (g : Grid) (late : Bool) : List Batch → Levels → WithTop ℝ
  | [], _ => 0
  | b :: bs, z => (allowed g z b).inf fun u => ↑(b.risk late u) + optimal g late bs u

end BlobLevels
