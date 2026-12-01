import Mathlib

/-!
# Canonical definitions for the frontier-cut counterexample

There are `n` one-character sequences, indexed by `0,...,n-1`, and one
two-character sequence `Y`.  Every pair of singleton characters has weight
`n`.  Singleton `i` has one further edge, of weight `3*n+i+1`, to position
`i % 2` of `Y`.  Each sequence pair therefore has at most one alignment edge.

The definitions below contain no theorem assumptions.  `Run` is a literal
sequence of legal alignment columns; `GreedyRun` additionally minimizes the
weight of edges lost at each frontier.  `ControlledRun` requires this rule
only while the frontier is an untouched suffix with at least ten singleton
characters.  This larger class permits arbitrary behavior afterwards and
captures the source algorithm, whose frontier then has one component and
one source strongly connected supercomponent.
-/

namespace GreedyTrace

open Finset
open scoped BigOperators

def matchWeight (n i : ℕ) : ℤ := 3 * (n : ℤ) + (i : ℤ) + 1

def early (R : Finset ℕ) : Finset ℕ := R.filter (fun i => i % 2 = 0)

def late (R : Finset ℕ) : Finset ℕ := R.filter (fun i => i % 2 = 1)

structure State where
  remaining : Finset ℕ
  nextY : ℕ
deriving DecidableEq

structure Column where
  nodes : Finset ℕ
  takeY : Bool
deriving DecidableEq

def singletonColumn (i : ℕ) : Column := ⟨{i}, false⟩

def Valid (s : State) (c : Column) : Prop :=
  c.nodes ⊆ s.remaining ∧
  (c.nodes.Nonempty ∨ c.takeY = true) ∧
  (c.takeY = true → s.nextY < 2)

instance (s : State) (c : Column) : Decidable (Valid s c) := by
  unfold Valid
  infer_instance

def after (s : State) (c : Column) : State :=
  ⟨s.remaining \ c.nodes, s.nextY + if c.takeY then 1 else 0⟩

def lostMatches (s : State) (c : Column) : Finset ℕ :=
  if s.nextY = 0 then
    if c.takeY then (early s.remaining \ c.nodes) ∪ late c.nodes else c.nodes
  else if s.nextY = 1 then
    if c.takeY then late s.remaining \ c.nodes else late c.nodes
  else ∅

def loss (n : ℕ) (s : State) (c : Column) : ℤ :=
  (n : ℤ) * (c.nodes.card : ℤ) *
      ((s.remaining.card : ℤ) - (c.nodes.card : ℤ)) +
    ∑ i ∈ lostMatches s c, matchWeight n i

def gainedMatches (s : State) (c : Column) : Finset ℕ :=
  if c.takeY then
    if s.nextY = 0 then early c.nodes
    else if s.nextY = 1 then late c.nodes else ∅
  else ∅

def gain (n : ℕ) (s : State) (c : Column) : ℤ :=
  (n : ℤ) * (c.nodes.card.choose 2 : ℤ) +
    ∑ i ∈ gainedMatches s c, matchWeight n i

def Minimum (n : ℕ) (s : State) (c : Column) : Prop :=
  Valid s c ∧ ∀ d, Valid s d → loss n s c ≤ loss n s d

def suffix (n k : ℕ) : State := ⟨Finset.Ico k n, 0⟩

def initial (n : ℕ) : State := suffix n 0

def PrefixState (n : ℕ) (s : State) : Prop :=
  ∃ k, k + 10 ≤ n ∧ s = suffix n k

inductive Run (n : ℕ) : State → ℤ → Prop
  | done : Run n ⟨∅, 2⟩ 0
  | step (s : State) (c : Column) (q : ℤ)
      (legal : Valid s c) (tail : Run n (after s c) q) :
      Run n s (gain n s c + q)

inductive ControlledRun (n : ℕ) : State → ℤ → Prop
  | done : ControlledRun n ⟨∅, 2⟩ 0
  | step (s : State) (c : Column) (q : ℤ)
      (legal : Valid s c)
      (minimal : PrefixState n s → Minimum n s c)
      (tail : ControlledRun n (after s c) q) :
      ControlledRun n s (gain n s c + q)

inductive GreedyRun (n : ℕ) : State → ℤ → Prop
  | done : GreedyRun n ⟨∅, 2⟩ 0
  | step (s : State) (c : Column) (q : ℤ)
      (minimal : Minimum n s c) (tail : GreedyRun n (after s c) q) :
      GreedyRun n s (gain n s c + q)

def budget (n : ℕ) (R : Finset ℕ) : ℤ :=
  (n : ℤ) * (R.card.choose 2 : ℤ) + ∑ i ∈ R, matchWeight n i

/- A column assignment is an ordinary alignment after empty columns are removed.
   The singleton sequences impose no order relation; the two Y positions must
   occur in increasing order. -/
structure Alignment (n : ℕ) where
  singletonColumn : Fin n → ℕ
  yColumn : Fin 2 → ℕ
  yOrder : yColumn 0 < yColumn 1

def alignmentScore {n : ℕ} (a : Alignment n) : ℤ :=
  (∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
    if ∀ i ∈ P, ∀ j ∈ P, a.singletonColumn i = a.singletonColumn j
    then (n : ℤ) else 0) +
  ∑ i : Fin n,
    if a.singletonColumn i = a.yColumn ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
    then matchWeight n i.val else 0

def cliqueAlignment (n : ℕ) : Alignment n where
  singletonColumn := fun _ => 0
  yColumn := fun i => i.val
  yOrder := by decide

def cliqueLowerBound (n : ℕ) : ℤ := (n : ℤ) * (n.choose 2 : ℤ)

end GreedyTrace
