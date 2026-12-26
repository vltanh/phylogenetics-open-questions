module
public import FragmentLaw.TileDefs
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

def coin (p : ℝ) (b : Bool) := if b then p else 1-p

variable {I : Type} [DecidableEq I] [Fintype I]

def bits (q : I → ℝ) (s : ℝ) (f : I → Bool × Bool) :=
  ∏ i, (coin (q i) (f i).1 * coin s (f i).2)

def long (i : I) (D : Finset I) (f : I → Bool × Bool) :=
  f i = (true,true) ∧ ∀ j ∈ D, (f j).1 = false

def localWeight (q : I → ℝ) (s : ℝ) (i : I) (D : Finset I) (j : I) (x : Bool × Bool) :=
  if ((j = i → x = (true,true)) ∧ (j ∈ D → x.1 = false))
  then coin (q j) x.1 * coin s x.2 else 0

end FragmentLaw
