module

public import UnrootedMDC.Defs

@[expose] public section

namespace UnrootedMDC

/-- Sparse segment trees over a fixed binary address space. An empty node
represents the entire empty interval without allocating its descendants. -/
inductive Segment : Nat → Type where
  | empty {h : Nat} : Segment h
  | point : Segment 0
  | branch {h : Nat} : Segment h → Segment h → Segment (h + 1)

namespace Segment

def Address : Nat → Type
  | 0 => Unit
  | h + 1 => Bool × Address h

def nodes {h : Nat} : Segment h → Nat
  | .empty => 0
  | .point => 1
  | .branch a b => 1 + nodes a + nodes b

def contains {h : Nat} : Segment h → Address h → Bool
  | .empty, _ => false
  | .point, _ => true
  | .branch a b, (side, tail) => if side then contains b tail else contains a tail

def singleton : (h : Nat) → Address h → Segment h
  | 0, _ => .point
  | h + 1, (side, tail) => if side then .branch .empty (singleton h tail)
      else .branch (singleton h tail) .empty

def merge {h : Nat} : Segment h → Segment h → Segment h
  | .empty, b => b
  | a, .empty => a
  | .point, .point => .point
  | .branch a b, .branch c d => .branch (merge a c) (merge b d)

/-- One unit for each call, including calls which return an existing subtree. -/
def mergeCalls {h : Nat} : Segment h → Segment h → Nat
  | .empty, _ => 1
  | _, .empty => 1
  | .point, .point => 1
  | .branch a b, .branch c d => 1 + mergeCalls a c + mergeCalls b d

def build {α : Type} {h : Nat} (f : α → Segment h) : Tree α → Segment h
  | .leaf x => f x
  | .fork a b => merge (build f a) (build f b)

def buildCalls {α : Type} {h : Nat} (f : α → Segment h) : Tree α → Nat
  | .leaf _ => 0
  | .fork a b => buildCalls f a + buildCalls f b + mergeCalls (build f a) (build f b)

def initialNodes {α : Type} {h : Nat} (f : α → Segment h) : Tree α → Nat
  | .leaf x => nodes (f x)
  | .fork a b => initialNodes f a + initialNodes f b

def internalNodes {α : Type} : Tree α → Nat
  | .leaf _ => 0
  | .fork a b => internalNodes a + internalNodes b + 1

end Segment
end UnrootedMDC
