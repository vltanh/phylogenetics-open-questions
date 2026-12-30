module

public import StrandFibres.TreeDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {ι : Type*} [Fintype ι]

def evaluateRows (A : Table ι) (v : ι → ℝ) : ι → ℝ :=
  fun j => ∑ k, A j k * v k

def contrasted (c : Equiv.Perm ι) (A : Table ι) : Table ι :=
  fun j k => A (c j) (c k)

def contrastSystem (c : Equiv.Perm ι) (J : Table ι) (v : ι → ℝ) : Prop :=
  evaluateRows (contrasted c J) v = evaluateRows J (fun _ => 1)

def observedScore (J : Table ι) (v : ι → ℝ) : ℝ := ∑ j, evaluateRows J v j

end StrandFibres
