module
public import FixedTaxonLikelihood.Defs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihood

def scorePoly {d m : ℕ} (p : Factors d m) (c : Counts m) (i : Fin d) :
    MvPolynomial (Fin d) ℚ :=
  ∑ s, C (c s : ℚ) * pderiv i (p s) * ∏ q ∈ univ.erase s, p q

end FixedTaxonLikelihood
