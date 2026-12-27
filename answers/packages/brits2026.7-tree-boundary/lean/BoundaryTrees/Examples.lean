module

public import BoundaryTrees.Profiles
public import BoundaryTrees.Freedom

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

abbrev Taxon := Fin 5

def half : Spectrum := fun h => if h = 0 then 1 else 1/2
def kim (a t : ℝ) : Spectrum := fun h => if h = 0 then 1 else if h = (0,1) then t else a

def tips : Finset (Finset Taxon) := {{0},{1},{2},{3},{0,1,2,3}}
def lower : Finset Taxon := {0,1}
def upper : Finset Taxon := {2,3}
def around : Finset Taxon := {0,1,2}
def across : Finset Taxon := {0,2}
def suffix : Finset Taxon := {1,2,3}

def triangle : Cycle Taxon where
  n := 1
  edge := 0
  hub := {4}
  left := fun _ => around
  disjoint := by decide
  exposed := by decide
  parents := by decide

def sun : Cycle Taxon where
  n := 3
  edge := 1
  hub := {4}
  left := ![({0} : Finset Taxon),lower,around]
  disjoint := by decide
  exposed := by decide
  parents := by decide

def displayLeft := insert suffix (insert upper tips)
def displayRight := insert around (insert lower tips)

def sunData : CycleData sun where
  prob := 1/2
  d := half
  e := half
  back := fun i => if i = sun.edge then kim (1/4) 1 else identity

def triData : CycleData triangle where
  prob := 1/2
  d := half
  e := half
  back := fun _ => half

def halfOn (F : Finset (Finset Taxon)) (s : Finset Taxon) :=
  if s ∈ F then half else identity

def exampleSignal {C : Cycle Taxon} (d : CycleData C) (F : Finset (Finset Taxon)) :
    Signal Taxon := fun g => extend one F (halfOn F) g * d.core (balance 4 g)

def triangleNet (s : Finset Taxon) (m : s.Nonempty) : Network Taxon where
  free := insert s (insert around tips)
  proper := by
    intro t h
    rcases mem_insert.mp h with e|e
    · rw [e];exact m
    exact (by decide : ∀ t ∈ insert around tips, t.Nonempty) _ e
  count := 1
  block := fun _ => triangle.block 4

def firstNet := triangleNet lower (by decide)
def otherNet := triangleNet across (by decide)
def commonNet : Network Taxon where
  free := insert around tips
  proper := by decide
  count := 1
  block := fun _ => triangle.block 4

end
end BoundaryTrees
