import Mathlib

/-! Definitions for the deterministic density transform. No statistical limit is assumed here. -/
namespace StarDensity
noncomputable section

def scalarSum (g : ℝ ≃o ℝ) (a b c t : ℝ) : ℝ :=
  g.symm (t + a) + g.symm (t + b) + g.symm (t + c)

def lower (g : ℝ ≃o ℝ) (a b c : ℝ) : ℝ := g 0 - max a (max b c)
def upper (g : ℝ ≃o ℝ) (a b c : ℝ) : ℝ := g 0 - min a (min b c)

def prob1 (f₁ f₂ f₃ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f₁ x / (f₁ x + f₂ y + f₃ (-x-y))
def prob2 (f₁ f₂ f₃ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f₂ y / (f₁ x + f₂ y + f₃ (-x-y))

def j11 (A B C a c : ℝ) : ℝ :=
  (A*a*(A+B+C) - A*(A*a-C*c)) / (A+B+C)^2
def j12 (A B C b c : ℝ) : ℝ :=
  (-A*(B*b-C*c)) / (A+B+C)^2
def j21 (A B C a c : ℝ) : ℝ :=
  (-B*(A*a-C*c)) / (A+B+C)^2
def j22 (A B C b c : ℝ) : ℝ :=
  (B*b*(A+B+C) - B*(B*b-C*c)) / (A+B+C)^2

def jacobian (A B C a b c : ℝ) : ℝ :=
  j11 A B C a c * j22 A B C b c - j12 A B C b c * j21 A B C a c

def logOddsDet (a b c : ℝ) : ℝ := (a+c)*(b+c)-c*c

def densityExpression (p q r a b c gaussian : ℝ) : ℝ :=
  gaussian / (p*q*r*(a*b+a*c+b*c))

/-- Unnormalized half-line Gaussian Laplace kernel. Its common scale cancels. -/
def kernel (z : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (z*u-u^2/2)
def kernelPrime (z : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (z*u-u^2/2)
def kernelLog (z : ℝ) : ℝ := Real.log (kernel z)
def kernelSlope (z : ℝ) : ℝ := kernelPrime z / kernel z

end
end StarDensity
