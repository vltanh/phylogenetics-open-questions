module
public import FragmentLaw.Masks
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

def rates : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-4,2,2,0; 2,-7,0,5; 2,0,-7,5; 0,5,5,-10]

def modes : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,4,0,1; 1,-1,1,-3; 1,-1,-1,-3; 1,-2,0,5]

def eig : Fin 4 → ℝ := ![0,-5,-7,-16]

def norms : Fin 4 → ℝ := ![4,22,2,44]

end FragmentLaw
