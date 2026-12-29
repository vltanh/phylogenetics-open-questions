module

public import RootBlob.ProcessDefs

@[expose] public section

noncomputable section

namespace RootBlob.Process

open MeasureTheory

/-- Intervals along the internal edge of a quartet with no branching blob.
An ordinary interval may represent a nontrapping replacement edge. -/
inductive Span where
  | ordinary (t : ℝ) (ht : 0 ≤ t)
  | trapped {E Ω : Type} [Fintype E] [DecidableEq E] [MeasurableSpace Ω]
      (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] (u v : E)

/-- Length of the interval after quartet-preserving replacement. -/
def Span.length : Span → ℝ
  | .ordinary t _ => t
  | @Span.trapped _ _ _ _ _ N μ _ u v => Network.effective (N.matching μ u v)

/-- The three unrooted quartet topologies. -/
abbrev Topology := Fin 3

/-- Single-descendant hybrid reduction. A `cycle` terminal records an invocation
of the lowest-hybrid criterion on a 3-blob and leaves the quartet law unrestricted. -/
inductive Peel where
  | tree (i : Topology) (internal : List Span)
  | split (p : ℝ) (hp : 0 < p) (hp' : p < 1) (left right : Peel)
  | cycle (display : Topology → Prop) (prob : Topology → ℝ)

namespace Peel

def Displays : Peel → Topology → Prop
  | tree i _, j => i = j
  | split _ _ _ l r, j => l.Displays j ∨ r.Displays j
  | cycle d _, j => d j

def cf : Peel → Topology → ℝ
  | tree i path, j =>
    let s := Real.exp (-(path.map Span.length).sum)
    s / 3 + if i = j then 1 - s else 0
  | split p _ _ l r, j => p * l.cf j + (1 - p) * r.cf j
  | cycle _ q, j => q j

def Anomalous (x : Peel) : Prop :=
  ∃ i j, x.Displays i ∧ ¬x.Displays j ∧ x.cf i < x.cf j

def HasCycle : Peel → Prop
  | tree _ _ => False
  | split _ _ _ l r => l.HasCycle ∨ r.HasCycle
  | cycle _ _ => True

/-- The survival component of the no-cycle decomposition. -/
def survival : Peel → ℝ
  | tree _ path => Real.exp (-(path.map Span.length).sum)
  | split p _ _ l r => p * l.survival + (1 - p) * r.survival
  | cycle _ _ => 0

/-- Total resolved mass routed to a topology. -/
def weight : Peel → Topology → ℝ
  | tree i path, j => if i = j then 1 - Real.exp (-(path.map Span.length).sum) else 0
  | split p _ _ l r, j => p * l.weight j + (1 - p) * r.weight j
  | cycle _ _, _ => 0

/-- An occurrence of a topology with positive effective internal length. -/
def Positive : Peel → Topology → Prop
  | tree i path, j => i = j ∧ 0 < (path.map Span.length).sum
  | split _ _ _ l r, j => l.Positive j ∨ r.Positive j
  | cycle _ _, _ => False

end Peel

/-- Data for applying the quartet reduction to a class of networks `A`.
The alternatives encode the tree case, the lowest-hybrid witness, and
conditioning on a hybrid with a single descendant. -/
structure Reductions (A : Type*) where
  rank : A → ℕ
  displays : A → Topology → Prop
  score : A → Topology → ℝ
  containsCycle : A → Prop

/-- Graph hypotheses for the reduction induction. -/
def Reductions.TreeHybridRules {A : Type*} (r : Reductions A) : Prop :=
  ∀ a, r.containsCycle a ∨
    (∃ i path, r.displays a = (Peel.tree i path).Displays ∧ r.score a = (Peel.tree i path).cf) ∨
    (∃ (p : ℝ) (b c : A), 0 < p ∧ p < 1 ∧ r.rank b < r.rank a ∧ r.rank c < r.rank a ∧
      (∀ i, r.displays a i ↔ r.displays b i ∨ r.displays c i) ∧
      (∀ i, r.score a i = p * r.score b i + (1 - p) * r.score c i) ∧
      (r.containsCycle b ∨ r.containsCycle c → r.containsCycle a))

end RootBlob.Process
