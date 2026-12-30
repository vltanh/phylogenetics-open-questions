module

public import StrictTransfer.SearchDefs
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace StrictTransfer
open Finset

/-- A, B, C, D are indexed by 0, 1, 2, 3. The species tree is B(C(AD)). -/
abbrev Taxon := Fin 4

def sampleTree : Finset (Finset Taxon) :=
  {{0}, {1}, {2}, {3}, {0,3}, {2,0,3}, {1,2,0,3}}

def geneTree : Finset (Finset Taxon) :=
  {{0}, {1}, {2}, {3}, {2,3}, {1,2,3}, {0,1,2,3}}

abbrev Sample := ↥sampleTree

def tip (i : Taxon) : Sample := ⟨{i}, by fin_cases i <;> decide⟩

def top : Sample := ⟨{1,2,0,3}, by decide⟩

def twice : Word Sample 2 :=
  fun i => if i = 0 then (tip 2,tip 3) else (tip 1,tip 3)

/-- An extra outgroup bearing no sampled gene. -/
def extendedTree : Finset (Finset (Fin 5)) :=
  {{0}, {1}, {2}, {3}, {4}, {0,3}, {2,0,3}, {1,2,0,3}, {4,1,2,0,3}}

abbrev Full := ↥extendedTree

def embedTip (i : Taxon) : Full := ⟨{i.castSucc}, by fin_cases i <;> decide⟩

def fullTop : Full := ⟨{4,1,2,0,3}, by decide⟩

def once : Word Full 1 := fun _ => (embedTip 0,⟨{4},by decide⟩)

def tryOne (r d : Sample) : Bool :=
  if r = top ∨ d = top ∨ r ≤ d ∨ d ≤ r then false
  else decide (family (fun _ : Fin 1 => (r,d)) tip
    (firstGap (fun _ : Fin 1 => (r,d))) = geneTree)

end StrictTransfer
