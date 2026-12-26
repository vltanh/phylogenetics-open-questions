module

public import QuintetIdeals.GraphDefs

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial


/-- Pullback of the affine coordinate change a↦a−qk, c↦c+qk, d↦d−qk, f↦f+qk, k↦rk. -/
def changeRow (q r : ℂ) : Observed →+* Observed :=
  eval₂Hom C ![a-C q*k,b,c+C q*k,d-C q*k,f+C q*k,C r*k]

def common4 := model4.comp (changeRow (-2/3) (5/3))
def common5 := model5.comp (changeRow (-1) 1)

def shared4 : Observed :=
  (k*s+2*numeratorCubic)*numeratorT^6 - 3*b*numeratorR^3*numeratorT^4 -
    numeratorSmall*b^3*numeratorR^6

def shared5 : Observed :=
  numeratorSmall*numeratorCubic^3 - (k*s-numeratorCubic)*numeratorR^3

def syzygyCoefficient : Observed :=
  3*numeratorT^4*numeratorR^3 + numeratorSmall *
    (numeratorCubic^2*numeratorT^4 + numeratorCubic*b*numeratorR^3*numeratorT^2 +
      b^2*numeratorR^6)

end QuintetIdeals
