module

public import GraphPruning.TableDefs

@[expose] public noncomputable section

namespace GraphPruning
open Finset

/-- A specified pattern of r ones and w zeros in a single population. -/
def block (r w : ℕ) (x : ℝ) := x^r * (1-x)^w

def slope (r w : ℕ) (x : ℝ) :=
  r * block (r-1) w x - w * block r (w-1) x

def curvature (r w : ℕ) (x : ℝ) :=
  r * slope (r-1) w x - w * slope r (w-1) x

def resetPart (u v : ℝ) (r w : ℕ) (x : ℝ) :=
  r*u*block (r-1) w x + w*v*block r (w-1) x -
    ((r:ℝ)+w)*(u+v)*block r w x

def mergePart (r w : ℕ) (x : ℝ) :=
  ((r:ℝ)*(r-1:ℝ)*block (r-1) w x + (w:ℝ)*(w-1:ℝ)*block r (w-1) x -
    ((r:ℝ)+w)*((r:ℝ)+w-1)*block r w x)/2

def branchPart (favored : Bool) (r w : ℕ) (x : ℝ) :=
  (r:ℝ)*block (r+1) w x + w*block r (w+1) x +
    (if favored then 2*r*block r (w+1) x else 2*w*block (r+1) w x) -
    ((r:ℝ)+w)*block r w x

/-- Motion of one carrier to a population with frequency y. -/
def movePart (r w : ℕ) (x y : ℝ) :=
  r*y*block (r-1) w x + w*(1-y)*block r (w-1) x -
    ((r:ℝ)+w)*block r w x

end GraphPruning
