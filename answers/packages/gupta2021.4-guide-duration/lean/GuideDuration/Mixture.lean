module
public import GuideDuration.Bounds

@[expose] public noncomputable section
namespace GuideDuration
open scoped BigOperators
open Choice

def meanVisit (q : ℚ) : Law
  | .worst => 1/10 + 9/10*q
  | .guide => 3/10*(1-q)
  | .best => 3/5*(1-q)

def leastRisk (q : ℚ) := max (-3/10) (-11/20 + 3/4*q)
def mostRisk (q : ℚ) := min (1/5) (min (3/5*q) (-1/50 + 18/25*q))

def Mix {I : Type} [Fintype I] (q : ℚ) (m : I → ℚ) (f : I → Law)
    (win : I → Choice) : Prop :=
  (∀ i, 0 ≤ m i) ∧ (∑ i, m i) = 1 ∧
  (∀ i, IsLaw (f i)) ∧ (∀ i j, f i j ≤ f i (win i)) ∧
  ∀ j, (∑ i, m i * f i j) = meanVisit q j

def excess {I : Type} [Fintype I] (m : I → ℚ) (win : I → Choice) :=
  ∑ i, m i * (exampleLaw guide - exampleLaw (win i))

def Attained (q y : ℚ) : Prop :=
  ∃ (m : Fin 3 → ℚ) (f : Fin 3 → Law) (win : Fin 3 → Choice),
    Mix q m f win ∧ excess m win = y

end GuideDuration
