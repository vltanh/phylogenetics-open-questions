import IncrementHardness.Main

namespace IncrementHardnessChallenge
open IncrementHardness
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem gap (C : Formula I J) (hC : DistinctVars C) (s : ℝ) :
    (Satisfiable C →
      ∃ D : Taxon I J → Taxon I J → ℝ,
        Fits (shift s (lower C)) D 0 ∧ Symmetric D ∧ FourPoint D) ∧
    (∀ D : Taxon I J → Taxon I J → ℝ, ∀ δ : ℝ, δ < 1/2 →
      Fits (shift s (lower C)) D δ → Symmetric D → FourPoint D → Satisfiable C) := by
  exact IncrementHardness.gap C hC s

end IncrementHardnessChallenge
