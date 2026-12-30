module

public import ThinBinets.GapData

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {ι : Type} [Fintype ι]

def separation (a b : Word ι) : ℝ :=
  ∑ i, if a i = b i then 0 else 1

def deltaScore (a b w : Word ι) := (agreement w a : ℝ) - agreement w b

def rankWord {n : ℕ} (k : ℕ) (f g : Fin n → ℕ) : Word (Pair n) :=
  fun i => flat k f g i.val.1 i.val.2

def planWord {n : ℕ} (t : Plan (Fin n)) : Word (Pair n) :=
  fun i => t.call i.val.1 i.val.2

end
end ThinBinets
