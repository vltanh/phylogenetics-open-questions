module

public import TwoCycleChains.ResponseDefs

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

/-- Parameter interval used in the complete quintet substitution example. -/
def window : Set ℝ := Set.Icc (1472/1000) (1473/1000)

def secondA (s : ℝ) := (s+2)/4
def secondB (s : ℝ) := 6859*(s+2)^3/438912
def cubeSum (s : ℝ) := 8*secondB s - 3*s
def xyProduct (s : ℝ) := (s^3 - cubeSum s)/(3*s)
def secondD (s : ℝ) := ((cubeSum s)^2 - 2*(xyProduct s)^3 + 4*cubeSum s + 6*xyProduct s)/16
def secondShift (s : ℝ) := (-(6859*(2-s)^4+16*s^3+64*s))/(1316736*s)

def mismatch (s : ℝ) := (5877441/8000000)*secondD s - (19/20*secondA s)^6

def fixedCycle : Segment := .cycle (1/2) (9/10) (9/10)

end TwoCycleChains
