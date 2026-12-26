module
public import TreeProjection.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

structure Step where
  a : Bool
  b : Bool
  c : Bool
  light : Bool
  center : Fin 5

def gapCost (x y : Fin 5) : ℕ := if x = y then 0 else 1

def heavy (s : Step) :=
  gapCost s.center (if s.a then 1 else 0) +
  gapCost s.center (if s.b then 2 else 0) +
  gapCost s.center (if s.c then 3 else 0)

def lightCost (s : Step) :=
  gapCost s.center (if s.light then 1 else 0)

def total (f : Step → ℕ) (w : List Step) := (w.map f).sum

def ca := fun s : Step => s.a.toNat
def cb := fun s : Step => s.b.toNat
def cc := fun s : Step => s.c.toNat
def cl := fun s : Step => s.light.toNat

def hi (x y z : ℕ) := max (max x y) z
def low (x y z : ℕ) := min (min x y) z

end TreeProjection
