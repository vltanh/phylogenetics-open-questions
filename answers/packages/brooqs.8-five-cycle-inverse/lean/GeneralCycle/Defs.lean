import Mathlib

-- BEGIN GENERAL-CYCLE DEFINITIONS
noncomputable section
namespace GeneralCycle

def crossLeft (u v : ℝ) : ℝ := u * (1-v) / (1-u)
def crossRight (u v : ℝ) : ℝ := v * (1-u) / (1-v)
def middleThird (p q : ℝ) : ℝ := p * (1+q) / (1+p)
def middleFourth (p q : ℝ) : ℝ := q * (1+p) / (1+q)
def sevenScalar (u : ℝ) : ℝ := (1-u)^2/u
def sevenPolynomial (K u : ℝ) : ℝ := u^2-(2+K)*u+1
def gap (t u : ℝ) : ℝ := 1-(2*t+u)/3
def coefficient (N SL SR : ℝ) : ℝ := N-(2*SL+SR)/3
def f01 (g xLeft xRight N SL SR SE : ℝ) : ℝ :=
  SR/3 + g*coefficient N SL SR +
    2*g*(1-xLeft)*SL/3 - (1-g)*(1-xRight)*SE/3
def recoverG (F N SL SR SE a b : ℝ) : ℝ :=
  (F-SR/3-2*a*SL/3+b*SE/3)/coefficient N SL SR
def recoverLeft (a g : ℝ) : ℝ := 1-a/g
def recoverRight (b g : ℝ) : ℝ := 1-b/(1-g)
def mixWeight (g i j d : ℝ) : ℝ :=
  g*i*(d-j-2)+(1-g)*(i-1)*(d-j-1)
def generalDelta (g i j d P xi xj : ℝ) : ℝ :=
  mixWeight g i j d * P * (1-xi)*(1-xj)/3
def weightedStep (ratio pref x : ℝ) : ℝ :=
  1-pref*ratio*(1-x)/x

end GeneralCycle
-- END GENERAL-CYCLE DEFINITIONS
