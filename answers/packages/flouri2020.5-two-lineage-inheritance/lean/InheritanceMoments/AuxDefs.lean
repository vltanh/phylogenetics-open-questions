module

public import InheritanceMoments.Defs

@[expose] public section
namespace InheritanceMoments

noncomputable section

def historyCoefficients (c : ℝ) : PulseHistory → ℝ × ℝ × ℝ
  | .mergedLeft => (0, c, 0)
  | .mergedRight => (c, -c, 0)
  | .leftLeft => (0, 0, 1 - c)
  | .leftRight => (0, 1 - c, -(1 - c))
  | .rightLeft => (0, 1 - c, -(1 - c))
  | .rightRight => (1 - c, -2 * (1 - c), 1 - c)

def compressedLaw (μ : Law) : Law :=
  twoPointLaw (Set.projIcc 0 1 zero_le_one (supportPoint μ))
    (Set.projIcc 0 1 zero_le_one (supportWeight μ))

end

end InheritanceMoments
