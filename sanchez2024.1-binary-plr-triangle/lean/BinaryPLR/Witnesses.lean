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


theorem label_admissible :
    AdmissibleTriple labelSpecies labelMap labelA labelB labelC := by decide +kernel


theorem path_admissible :
    AdmissibleTriple pathSpecies pathMap pathA pathB pathC := by decide +kernel

theorem label_size :
    (leafList labelA).length = 4 ∧ labelSpecies.length = 2 := by decide +kernel

theorem path_size :
    (leafList pathA).length = 5 ∧ pathSpecies.length = 3 := by decide +kernel

/-- Six exact directed-cost checks, independent of the real parameter. -/
theorem label_directed_costs :
    (directedPath labelMap labelA labelB, directedLabel labelA labelB) = (0, 0) ∧
    (directedPath labelMap labelB labelA, directedLabel labelB labelA) = (0, 0) ∧
    (directedPath labelMap labelA labelC, directedLabel labelA labelC) = (0, 2) ∧
    (directedPath labelMap labelC labelA, directedLabel labelC labelA) = (0, 2) ∧
    (directedPath labelMap labelB labelC, directedLabel labelB labelC) = (0, 1) ∧
    (directedPath labelMap labelC labelB, directedLabel labelC labelB) = (0, 2) := by decide +kernel

theorem path_directed_costs :
    (directedPath pathMap pathA pathB, directedLabel pathA pathB) = (0, 0) ∧
    (directedPath pathMap pathB pathA, directedLabel pathB pathA) = (0, 0) ∧
    (directedPath pathMap pathA pathC, directedLabel pathA pathC) = (2, 0) ∧
    (directedPath pathMap pathC pathA, directedLabel pathC pathA) = (0, 0) ∧
    (directedPath pathMap pathB pathC, directedLabel pathB pathC) = (1, 0) ∧
    (directedPath pathMap pathC pathB, directedLabel pathC pathB) = (0, 0) := by decide +kernel

theorem label_component_costs :
    (totalPath labelMap labelA labelB, totalLabel labelA labelB) = (0, 0) ∧
    (totalPath labelMap labelB labelC, totalLabel labelB labelC) = (0, 3) ∧
    (totalPath labelMap labelA labelC, totalLabel labelA labelC) = (0, 4) := by decide +kernel

theorem path_component_costs :
    (totalPath pathMap pathA pathB, totalLabel pathA pathB) = (0, 0) ∧
    (totalPath pathMap pathB pathC, totalLabel pathB pathC) = (1, 0) ∧
    (totalPath pathMap pathA pathC, totalLabel pathA pathC) = (2, 0) := by decide +kernel

theorem positive_label_admissible :
    AdmissibleTriple labelSpecies labelMap labelA positiveLabelB labelC := by decide +kernel

theorem positive_path_admissible :
    AdmissibleTriple pathSpecies pathMap positivePathA positivePathB positivePathC := by decide +kernel

theorem positive_label_component_costs :
    (totalPath labelMap labelA positiveLabelB, totalLabel labelA positiveLabelB) = (0, 2) ∧
    (totalPath labelMap positiveLabelB labelC, totalLabel positiveLabelB labelC) = (0, 1) ∧
    (totalPath labelMap labelA labelC, totalLabel labelA labelC) = (0, 4) := by decide +kernel

theorem positive_path_component_costs :
    (totalPath pathMap positivePathA positivePathB, totalLabel positivePathA positivePathB) = (1, 0) ∧
    (totalPath pathMap positivePathB positivePathC, totalLabel positivePathB positivePathC) = (1, 0) ∧
    (totalPath pathMap positivePathA positivePathC, totalLabel positivePathA positivePathC) = (3, 0) := by decide +kernel

theorem uniform_admissible :
    AdmissibleTriple uniformSpecies uniformMap uniformA uniformB uniformC := by decide +kernel

theorem uniform_size :
    (leafList uniformA).length = 9 ∧ uniformSpecies.length = 5 := by decide +kernel

theorem uniform_component_costs :
    (totalPath uniformMap uniformA uniformB, totalLabel uniformA uniformB) = (1, 2) ∧
    (totalPath uniformMap uniformB uniformC, totalLabel uniformB uniformC) = (1, 1) ∧
    (totalPath uniformMap uniformA uniformC, totalLabel uniformA uniformC) = (3, 4) := by decide +kernel

theorem compact_admissible :
    AdmissibleTriple pathSpecies pathMap compactA compactB compactC := by decide +kernel

theorem compact_size :
    (leafList compactA).length = 5 ∧ pathSpecies.length = 3 := by decide +kernel

theorem compact_component_costs :
    (totalPath pathMap compactA compactB, totalLabel compactA compactB) = (1, 0) ∧
    (totalPath pathMap compactB compactC, totalLabel compactB compactC) = (1, 2) ∧
    (totalPath pathMap compactA compactC, totalLabel compactA compactC) = (3, 3) := by decide +kernel

theorem uniform_directed_costs :
    (directedPath uniformMap uniformA uniformB, directedLabel uniformA uniformB) = (0, 1) ∧
    (directedPath uniformMap uniformB uniformA, directedLabel uniformB uniformA) = (1, 1) ∧
    (directedPath uniformMap uniformA uniformC, directedLabel uniformA uniformC) = (0, 2) ∧
    (directedPath uniformMap uniformC uniformA, directedLabel uniformC uniformA) = (3, 2) ∧
    (directedPath uniformMap uniformB uniformC, directedLabel uniformB uniformC) = (0, 0) ∧
    (directedPath uniformMap uniformC uniformB, directedLabel uniformC uniformB) = (1, 1) := by decide +kernel

theorem compact_directed_costs :
    (directedPath pathMap compactA compactB, directedLabel compactA compactB) = (0, 0) ∧
    (directedPath pathMap compactB compactA, directedLabel compactB compactA) = (1, 0) ∧
    (directedPath pathMap compactA compactC, directedLabel compactA compactC) = (0, 2) ∧
    (directedPath pathMap compactC compactA, directedLabel compactC compactA) = (3, 1) ∧
    (directedPath pathMap compactB compactC, directedLabel compactB compactC) = (0, 1) ∧
    (directedPath pathMap compactC compactB, directedLabel compactC compactB) = (1, 1) := by decide +kernel

end BinaryPLR
