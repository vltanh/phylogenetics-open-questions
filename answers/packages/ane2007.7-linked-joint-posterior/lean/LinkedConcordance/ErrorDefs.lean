module

public import LinkedConcordance.ModelDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}

def Duration.tail (d : Duration) (b : ℕ) : ℝ :=
  1 - ∑ j ∈ Finset.range (b + 1), d.weight j

def Duration.cut (d : Duration) (p : Matrix V V ℝ) (b : ℕ) (v : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ Finset.range (b + 1), d.weight j * (p ^ j).mulVec v i

def Epoch.truncate (e : Epoch V n k) (a : Mask n k) (b : ℕ) (v : V → ℝ) : V → ℝ :=
  e.duration.cut (e.chain.spectral a) b (fun i => v (e.relabel i))

def approximant (es : List (Epoch V n k)) (a : Mask n k) (b : Epoch V n k → ℕ)
    (v : V → ℝ) : V → ℝ :=
  es.foldr (fun e => e.truncate a (b e)) v

end LinkedConcordance
