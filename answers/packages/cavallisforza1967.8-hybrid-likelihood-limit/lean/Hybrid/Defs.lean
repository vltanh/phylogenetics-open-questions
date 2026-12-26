module
public import Mathlib
@[expose] public noncomputable section
namespace Hybrid

def rootLoss (u v q w a : ℝ) := q/(u+a) + Real.log (u+a) + w/(v+a) + Real.log (v+a)
def energy (t s x y z w : ℝ) :=
  2*(x^2+y^2+7)/t + ((x-z)^2+(y-w)^2)/(t*(s-1)) + ((z-11)^2+w^2)/(t*s)
def logs (t s : ℝ) := 2*Real.log t + Real.log (t*(s-1)) + Real.log (t*s)
def likelihoodLoss (t s x y z w : ℝ) := energy t s x y z w + logs t s
def innerX (s : ℝ) := 11/(4*s-1)
def rootX (s : ℝ) := (2*s-1)*innerX s
def K (s : ℝ) := 14+242/(4*s-1)
def fitAge (s : ℝ) := K s / 4
def profile (t s : ℝ) := K s/t + 4*Real.log t + Real.log (s-1) + Real.log s
def valley (s : ℝ) := 4 + 4*Real.log (fitAge s) + Real.log (s-1) + Real.log s
def poly (s : ℝ) := 112*s^3-596*s^2+640*s+57

def LS (a b i c t T : ℝ) := (a-t)^2 + (b-t)^2 + (i-T+t)^2 + (c-T)^2
def age (a b i c : ℝ) := (2*a+2*b-i+c)/5
def rootAge (a b i c : ℝ) := (a+b+2*i+3*c)/5
def terminalQ (s : ℝ) := (innerX s)^2+7
def internalQ (s : ℝ) := 4*(s-1)^2*(innerX s)^2
def lastQ (s : ℝ) := 4*s^2*(innerX s)^2
def nextAge (s : ℝ) := age (terminalQ s) (terminalQ s) (internalQ s) (lastQ s)
def nextRoot (s : ℝ) := rootAge (terminalQ s) (terminalQ s) (internalQ s) (lastQ s)
def step (s : ℝ) := (661*s^2-512*s+306)/(112*s^2+186*s+7)
def factor (s : ℝ) := (325*s-95)/(112*s^2+186*s+7)

end Hybrid
