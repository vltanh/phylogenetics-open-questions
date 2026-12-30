module

public import FoldingGap.OutputDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

/-- Input budgets. A positive hybrid optimum needs a repeated species. -/
structure Span where
  s : ℕ
  g : ℕ
  pos : Bool
  species : 2 ≤ s
  genes : s ≤ g
  repeatable : pos = true → s < g

namespace Span
variable (b : Span)

abbrev Index := Fin (b.g - 1)
abbrev Label := Fin b.s

def z : b.Label := ⟨0,by have := b.species; omega⟩
def o : b.Label := ⟨1,b.species⟩

def last : b.Index := ⟨b.g - 2,by have := b.species; have := b.genes; omega⟩

def prev (i : b.Index) : b.Index := ⟨i.val - 1,by omega⟩

def single (i : b.Index) : b.Label :=
  ⟨if b.g = b.s then i.val + 1 else
   if i.val = 1 then 0 else
   if i.val < b.s then i.val else
   if i.val + 1 < 2*b.s then i.val + 1 - b.s else 0, by
    have := b.species
    split_ifs <;> omega⟩

def comb : Gene b.Index b.Label where
  root := b.last
  branch i := if i.val = 0 then ∅ else {b.prev i}
  buds i := if i.val = 0 then [b.z,b.o] else [b.single i]
  tick i := b.g - i.val
  colors i := univ.filter (fun a => a.val ≤ i.val + (if b.g = b.s then 1 else 0) ∨ a.val = 1)
  spec i := b.pos = true ∧ i.val ≤ 1

abbrev Position := Fin (if b.pos then 2 else 1)

def q : b.Position := ⟨0,by split <;> decide⟩
def top : b.Position := ⟨if b.pos then 1 else 0,by split <;> decide⟩

def tiny : Gene b.Position b.Label where
  root := b.top
  branch i := if i.val = 0 then ∅ else {b.q}
  buds i := if i.val = 0 then univ.toList else [b.z]
  tick i := 1-i.val
  colors _ := univ
  spec _ := False

end Span

end FoldingGap
