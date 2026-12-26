module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Relation

@[expose] public section

namespace RankedDLT

variable {Node Candidate Family Scenario : Type*}

structure Move (Node : Type*) where
  slot : ℕ
  donorBranch : Node
  recipientBranch : Node
  deriving DecidableEq

def Move.branch (move : Move Node) (donor : Bool) : Node :=
  if donor then move.donorBranch else move.recipientBranch

inductive Vertex (Node : Type*) where
  | original (id : Node)
  | endpoint (slot : ℕ) (donor : Bool)
  deriving DecidableEq

def Move.endpoint (move : Move Node) (donor : Bool) : Vertex Node :=
  .endpoint move.slot donor

def time (rank : Node → ℕ) : Vertex Node → ℕ
  | .original id => 2 * rank id
  | .endpoint slot _ => 2 * slot + 1

def crosses (rank : Node → ℕ) (parent : Node → Node) (slot : ℕ) (branch : Node) : Prop :=
  rank (parent branch) ≤ slot ∧ slot < rank branch

def legal (rank : Node → ℕ) (parent : Node → Node) (move : Move Node) : Prop :=
  move.donorBranch ≠ move.recipientBranch ∧
    ∀ donor, crosses rank parent move.slot (move.branch donor)

def distinctSlots (moves : Finset (Move Node)) : Prop :=
  ∀ a ∈ moves, ∀ b ∈ moves, a.slot = b.slot → a = b

/-- Time-ordered arcs along the original branches, allowing omitted intermediate endpoints. -/
inductive Vertical (rank : Node → ℕ) (parent : Node → Node) (moves : Finset (Move Node)) :
    Vertex Node → Vertex Node → Prop
  | original (b : Node) (increasing : rank (parent b) < rank b) :
      Vertical rank parent moves (.original (parent b)) (.original b)
  | enter (m : Move Node) (side : Bool) (member : m ∈ moves) :
      Vertical rank parent moves (.original (parent (m.branch side))) (m.endpoint side)
  | leave (m : Move Node) (side : Bool) (member : m ∈ moves) :
      Vertical rank parent moves (m.endpoint side) (.original (m.branch side))
  | between (m n : Move Node) (side side' : Bool)
      (hm : m ∈ moves) (hn : n ∈ moves) (branch : m.branch side = n.branch side')
      (order : m.slot < n.slot) :
      Vertical rank parent moves (m.endpoint side) (n.endpoint side')

def Horizontal (moves : Finset (Move Node)) (u v : Vertex Node) : Prop :=
  ∃ m ∈ moves, u = m.endpoint true ∧ v = m.endpoint false

def SpeciesArc (rank : Node → ℕ) (parent : Node → Node) (moves : Finset (Move Node))
    (u v : Vertex Node) : Prop :=
  Vertical rank parent moves u v ∨ Horizontal moves u v

def bestAmong (score : Candidate → ℚ) (seed : Candidate) (scored : List Candidate) : Candidate :=
  match scored with
  | [] => seed
  | next :: rest =>
    bestAmong score (if score next < score seed then next else seed) rest

def improve (score : Candidate → ℚ) (alternatives : Candidate → List Candidate)
    (rounds : ℕ) (start : Candidate) : Candidate :=
  match rounds with
  | 0 => start
  | rounds + 1 =>
    let next := bestAmong score start (alternatives start)
    if score next < score start then improve score alternatives rounds next else start

def totalCost (families : Finset Family) (cost : Family → Scenario → ℚ)
    (scenario : Family → Scenario) : ℚ :=
  ∑ g ∈ families, cost g (scenario g)

end RankedDLT
