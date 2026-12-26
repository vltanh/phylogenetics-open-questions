module
public import FixedTaxonLikelihood.PruningDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihood

def quartetPlan : Plan 5 4 :=
  .fork (.fork (.tip 0 0) (.tip 1 1)) (.edge 2 (.fork (.tip 3 2) (.tip 4 3)))

def quartetFace (x : ℝ) : Parameters 5 := fun e => if e = 2 then x else 1

def edgeScore (a b : ℕ) (x : ℝ) : ℝ :=
  ((1 + 3*x)/16)^a * ((1-x)/16)^b

def bestEdge (a b : ℕ) : ℝ :=
  max 0 ((3*(a:ℝ)-b) / (3*(a+(b:ℝ))))

abbrev Four := Fin 4 × Fin 4 × Fin 4 × Fin 4

def quartetProb (x : Parameters 5) (s : Four) : ℝ :=
  eval₂ (algebraMap ℚ ℝ) x (site quartetPlan ![s.1,s.2.1,s.2.2.1,s.2.2.2])

def allPatterns (x : Parameters 5) : ℝ := ∏ s, quartetProb x s

end FixedTaxonLikelihood
