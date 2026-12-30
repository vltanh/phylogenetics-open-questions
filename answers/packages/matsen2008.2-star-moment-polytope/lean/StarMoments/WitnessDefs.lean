module

public import StarMoments.PatternDefs
public import StarMoments.CFNDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n k m : ℕ}

def outsideTable (f : Locations k m ↪ Fin n) (a : Choices k m) (z : Site n) : ℝ :=
  ((∑ e, starTable (endpoint (edges f a e)) z) - starTable (endpoint ∅) z) / (total k m - 1)

def obstruction (n : ℕ) :=
  degreeTwoDensity n (if n = 5 then 2 / 5 else hiddenParameter n)

def signedPattern (u : Fin k → Bool) (v : Fin m → Bool) (i : Fin (k+1)) (j : Fin m) : Bool :=
  Fin.cases (v j) (fun t => xor (u t) (v j)) i

end StarMoments
