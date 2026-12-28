module

public import OrderedDisplays.NetworkModel

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network



namespace Triangle

abbrev Taxon := Option Bool

def top : Node Taxon := .inr (∅,3)

def low : Node Taxon := .inr (∅,2)

def arc (m s x : Bool) : Arc Taxon :=
  if m = x ∧ s = false then (some top,3) else (some low,2)

/-- The reticulation feeds leaf m. State false selects the upper attachment. -/
def graph (m s : Bool) : Graph Taxon := fun v a =>
  (v = top ∧ a = (none,1)) ∨ (v = low ∧ a = (some top,1)) ∨
    (v = .inl none ∧ a = (none,1)) ∨
    ∃ x, v = .inl (some x) ∧ a = arc m s x

def route (m s : Bool) : Taxon → Route Taxon
  | none => [(.inl none,none,1)]
  | some x =>
    if m = x ∧ s = false then
      [(.inl (some x),some top,3),(top,none,1)]
    else
      [(.inl (some x),some low,2),(low,some top,1),(top,none,1)]

def reticulate (m x : Bool) : Prop :=
  ∃ a b, graph m false (.inl (some x)) a ∧ graph m true (.inl (some x)) b ∧ a.1 ≠ b.1

end Triangle

end Network

end OrderedDisplays
