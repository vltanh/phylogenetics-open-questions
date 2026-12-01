module
public import Bicomb.Model

@[expose] public noncomputable section
namespace BicombChallenge
open Bicomb

theorem valid_exchangeable_consistent :
    ProbabilityLaw markedLaw ∧ Exchangeable markedLaw ∧ SamplingConsistent markedLaw := by
  sorry

theorem fixed_survivor_order (x c : Labels) (hc : 2 ≤ c.card) (hp : c ⊂ x)
    (w : Word) (hw : w ∈ histories (x \ c)) :
    uniformMass (histories x) (fun u => c ∈ tree u ∧ eraseTo u (x \ c) = w) =
      (2 / ((x.card + 1).choose c.card : ℝ)) *
        uniformMass (histories x) (fun u => eraseTo u (x \ c) = w) := by
  sorry

theorem group_elimination : AllElimination markedLaw ∧ AllElimination combLaw := by
  sorry

theorem distinguishing_trees :
    markedLaw quartetLabels balanced = 1/15 ∧ combLaw quartetLabels balanced = 0 ∧
    markedLaw fiveLabels giraffe = 0 ∧ pdaLaw fiveLabels giraffe = 1/105 ∧
    yuleLaw fiveLabels giraffe = 1/90 := by
  sorry

theorem counterexample :
    ProbabilityLaw markedLaw ∧ Exchangeable markedLaw ∧ SamplingConsistent markedLaw ∧
    AllElimination markedLaw ∧ ¬ SameFamily markedLaw combLaw ∧
    ¬ SameFamily markedLaw pdaLaw ∧ ¬ SameFamily markedLaw yuleLaw := by
  sorry

theorem forbidden_giraffe (p : Law) (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) :
    BicombSupport p ↔ p fiveLabels giraffe = 0 := by
  sorry

theorem classify_bicombs (p : Law) (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) :
    PairElimination p ↔ SameFamily p combLaw ∨ SameFamily p markedLaw := by
  sorry

end BicombChallenge
