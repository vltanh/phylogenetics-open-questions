module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace GDLPooled

def branchDispersion (birth death t : ℝ) : ℝ :=
  if birth = death then 2 * birth * t
  else (birth + death) / (birth - death) * (1 - Real.exp (-(birth - death) * t))

def recoverTime (birth death τ : ℝ) : ℝ :=
  if birth = death then τ / (2 * birth)
  else -Real.log (1 - (birth - death) * τ / (birth + death)) / (birth - death)

/-- Extinction parameter of the explicit linear birth--death count law. -/
def extinctionProb (birth death t : ℝ) : ℝ :=
  if birth = death then birth * t / (1 + birth * t)
  else death * (1 - Real.exp (-(birth - death) * t)) /
    (birth - death * Real.exp (-(birth - death) * t))

/-- Positive-count geometric ratio of that same count law. -/
def geometricRatio (birth death t : ℝ) : ℝ :=
  if birth = death then birth * t / (1 + birth * t)
  else birth * (1 - Real.exp (-(birth - death) * t)) /
    (birth - death * Real.exp (-(birth - death) * t))

end GDLPooled
