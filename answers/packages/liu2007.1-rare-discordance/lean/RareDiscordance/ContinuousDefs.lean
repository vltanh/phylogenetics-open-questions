module

public import RareDiscordance.ModelDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {I X : Type*}

def betaMoment (a b u v : ℕ) : ℚ := rising a u * rising b v / rising (a + b) (u + v)

abbrev Powers (I : Type*) := I → ℕ × ℕ

def monomial [Fintype I] (d : Powers I) (x : I → ℝ) : ℝ :=
  ∏ i, x i ^ (d i).1 * (1 - x i) ^ (d i).2

def betaProduct [Fintype I] (a b : I → ℕ) (d : Powers I) : ℝ :=
  ∏ i, (betaMoment (a i) (b i) (d i).1 (d i).2 : ℝ)

def betaPrior [Fintype I] (a b : I → ℕ) : Measure (I → ℝ) :=
  Measure.pi fun i => ProbabilityTheory.betaMeasure (a i) (b i)

def propagate [Fintype X] (inc : X → Powers I) (pay : Powers I → ℝ) :
    List (X → ℝ) → Powers I → ℝ
  | [], d => pay d
  | l :: ls, d => ∑ c, l c * propagate inc pay ls (d + inc c)

def integratedModel [Fintype I] [Fintype X] (inc : X → Powers I)
    (ls : List (X → ℝ)) (d : Powers I) (x : I → ℝ) : ℝ :=
  monomial d x * ∏ i, ∑ c, ls.get i c * monomial (inc c) x

end RareDiscordance
