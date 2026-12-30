module

public import InheritanceMoments.EngineDefs
public import InheritanceMoments.SiteDefs

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

def fixedLaw (x : unitInterval) : Law := ⟨Measure.dirac x, inferInstance⟩

/-- A fresh class draw at the current locus followed by independent pulse draws. -/
def mixture {C I : Type*} [Fintype C] [Fintype I] (w : C → ℝ) (μ : C → I → Law) :
    Measure (I → unitInterval) :=
  ∑ c, ENNReal.ofReal (w c) • (independentLaw (μ c) : Measure (I → unitInterval))

def meanAtom {C I : Type*} [Fintype C] [Fintype I]
    (w : C → ℝ) (μ : C → I → Law) (j : I → ℕ) (a : Atom I) : ℝ :=
  a.coeff * Real.exp (-a.exposure) *
    (∑ c, w c * ∏ i, mixedMoment (μ c i) (a.left i + j i) (a.right i))

end

end InheritanceMoments
