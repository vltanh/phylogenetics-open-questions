module

public import PairwiseAmbiguity.Defs
public import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

def alternatives (a : Fin 4 → ℝ) (z : ℝ) : Fin 4 → ℝ :=
  ![a 0/2, a 1*z, a 2/8, a 3/2]

def competitor (a : Fin 4 → ℝ) (z : ℝ) : PairVector :=
  fidelity .ac_bd (alternatives a z) (1/2)

def residue (r u : PairVector) (w : ℝ) : PairVector :=
  fun i => (r i - w * u i) / (1-w)

def numerator (a : Fin 4 → ℝ) (w : ℝ) (v : PairVector) : ℝ :=
  (v 1 - w*a 0*a 2/16)*v 4 - (v 2 - w*a 0*a 3/8)*v 3

def denominator (a : Fin 4 → ℝ) (w : ℝ) (v : PairVector) : ℝ :=
  w * ((v 1 - w*a 0*a 2/16)*a 1*a 3/2 - (v 2 - w*a 0*a 3/8)*a 1*a 2/16)

def rootScale (a : Fin 4 → ℝ) (w : ℝ) (v : PairVector) : ℝ :=
  numerator a w v / denominator a w v

def exchange (r : PairVector) : PairVector := ![r 0,r 2,r 1,r 4,r 3,r 5]

def relabel (a : Fin 4 → ℝ) : Fin 4 → ℝ := ![a 0,a 1,a 3,a 2]

def triangles (r : PairVector) (T : ℝ → ℝ → ℝ → Prop) : Prop :=
  T (r 0) (r 1) (r 3) ∧ T (r 0) (r 2) (r 4) ∧
  T (r 5) (r 1) (r 2) ∧ T (r 5) (r 3) (r 4)

def multiplicative (x y z : ℝ) : Prop :=
  x*y < z ∧ x*z < y ∧ y*z < x

def triangular (x y z : ℝ) : Prop :=
  z < x+y ∧ y < x+z ∧ x < y+z

def positiveMetric (d : PairVector) : Prop :=
  (∀ i, 0 < d i) ∧ triangles d triangular

end PairwiseAmbiguity
