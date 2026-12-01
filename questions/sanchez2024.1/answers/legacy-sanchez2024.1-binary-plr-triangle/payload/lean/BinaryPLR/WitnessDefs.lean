module

public import BinaryPLR.Defs

@[expose] public section

namespace BinaryPLR

open Tree Event

def dup := Tree.fork Event.duplication
def spec := Tree.fork Event.speciation

def a₁ := leaf 0
def b₁ := leaf 1
def a₂ := leaf 2
def b₂ := leaf 3
def c₁ := leaf 4

def balanced := dup (dup a₁ b₁) (dup a₂ b₂)
def comb := dup (dup (dup a₁ b₁) a₂) b₂

def labelSpecies : List Path := [[false], [true]]
def labelMap (g : Nat) : Path := if g = 0 ∨ g = 2 then [false] else [true]
def labelA := balanced
def labelB := comb
def labelC := dup (spec a₁ b₁) (spec a₂ b₂)

def pathSpecies : List Path := [[false, false], [false, true], [true]]
def pathMap (g : Nat) : Path :=
  if g = 4 then [true]
  else if g = 0 ∨ g = 2 then [false, false] else [false, true]
def pathA := dup comb c₁
def pathB := dup balanced c₁
def pathC := dup (dup a₁ b₁) (dup (dup a₂ b₂) c₁)

/-- The positive-distance label witness changes one label of the bridge. -/
def positiveLabelB := dup (dup (spec a₁ b₁) a₂) b₂

/-- Positive-distance path witnesses; all internal events are duplications. -/
def positivePathA := dup a₁ (dup b₁ (dup (dup a₂ b₂) c₁))
def positivePathB := dup a₁ (dup (dup b₁ (dup a₂ b₂)) c₁)
def positivePathC := dup a₁ (dup (dup (dup b₁ b₂) a₂) c₁)

def shiftGenes (k : Nat) : Tree → Tree
  | .leaf g => .leaf (k + g)
  | .fork e l r => .fork e (shiftGenes k l) (shiftGenes k r)

/-- A single fixed witness for every convex or nonzero nonnegative weighting. -/
def uniformSpecies : List Path :=
  [[false, false], [false, true], [true, false, false], [true, false, true], [true, true]]
def uniformMap (g : Nat) : Path :=
  if g < 4 then false :: labelMap g else true :: pathMap (g - 4)
def uniformA := spec labelA (shiftGenes 4 positivePathA)
def uniformB := spec positiveLabelB (shiftGenes 4 positivePathB)
def uniformC := spec labelC (shiftGenes 4 positivePathC)

/-- Five-gene witness for every weight, allowing one zero distance at α = 0. -/
def compactA := positivePathA
def compactB := positivePathB
def compactC := dup a₁ (spec (dup (dup b₁ b₂) a₂) c₁)

end BinaryPLR
