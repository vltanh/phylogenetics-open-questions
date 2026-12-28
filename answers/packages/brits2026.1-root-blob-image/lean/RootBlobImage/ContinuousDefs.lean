module

public import RootBlobImage.Defs

@[expose] public section
noncomputable section

namespace RootBlobImage

/-- In the K2P convention x=z, nonnegative continuous-time rates are equivalent
to y >= x^2, once the positive eigenvalue requirements are imposed. -/
def squareGap (a : Channel) : ℝ := a.y - a.x ^ 2

def RateCompatible (a : Channel) : Prop := a.x ^ 2 ≤ a.y

def RateInterior (a : Channel) : Prop := a.x ^ 2 < a.y

def ContinuousK2P (a : Channel) : Prop := InFamily .K2P a ∧ RateCompatible a

def RateBlob (b : Blob) : Prop :=
  RateCompatible b.rootU ∧ RateCompatible b.rootV ∧
  RateCompatible b.uL ∧ RateCompatible b.vL ∧
  RateCompatible b.uR ∧ RateCompatible b.vR ∧
  RateCompatible b.outL ∧ RateCompatible b.outR

def ContinuousBlob (b : Blob) : Prop := HasFamily .K2P b ∧ RateBlob b

/-- Strictly positive transition entries, but one continuous-time rate is zero. -/
def continuousBoundary : Channel := ⟨1/2,1/4,1/2⟩

def rateMargin (a : Channel) : ℝ := min (margin a) (1-a.x^2/a.y)
def rateTime (a : Channel) : ℝ := 1-rateMargin a/8
def rateLift (a : Channel) : Blob := liftAt a (rateTime a)

end RootBlobImage
