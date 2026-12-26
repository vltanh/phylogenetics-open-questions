module
public import LevelTwoWern.Scaffold
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset
open scoped Classical

def neighbors (N : Network) (B : Finset ℕ) (a : ℕ) : Finset ℕ :=
  B.filter (UAdj N a)

/-- Three internally disjoint paths of length three from u to v. -/
structure ThreeArms (N : Network) (B : Finset ℕ) where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  nodup : [u,a,b,c,x,y,z,v].Nodup
  nodes : [u,a,b,c,x,y,z,v].toFinset = B
  ua : UAdj N u a
  ub : UAdj N u b
  uc : UAdj N u c
  ax : UAdj N a x
  by' : UAdj N b y
  cz : UAdj N c z
  xv : UAdj N x v
  yv : UAdj N y v
  zv : UAdj N z v

end LevelTwoWern
