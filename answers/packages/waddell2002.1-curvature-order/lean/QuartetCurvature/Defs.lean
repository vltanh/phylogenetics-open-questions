import Mathlib

noncomputable section
open scoped BigOperators Classical

namespace QuartetCurvatureChallenge

abbrev PatternClass := Fin 3 → Fin 2
abbrev Frequency := PatternClass → ℝ
abbrev Edges := Fin 5 → ℝ

inductive Split where
  | split12 | split13 | split14
  deriving DecidableEq

def tipOrder : Split → Fin 4 → Fin 4
  | .split12 => ![0, 1, 2, 3]
  | .split13 => ![0, 2, 1, 3]
  | .split14 => ![0, 3, 1, 2]

def representative (p : PatternClass) : Fin 4 → Fin 2 := Fin.cases 0 p

def spin (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def relativeSign (i j : Fin 2) : Fin 2 := if i = j then 0 else 1

def parityTriple (s : Split) (p : PatternClass) : Fin 2 × Fin 2 × Fin 2 :=
  let state := fun i => representative p (tipOrder s i)
  (relativeSign (state 0) (state 1), relativeSign (state 2) (state 3),
    relativeSign (state 0) (state 2))

def probability (s : Split) (f : Edges) (p : PatternClass) : ℝ :=
  let tip := fun i => representative p (tipOrder s i)
  let edge := fun (i : Fin 5) x y => (1 + f i * spin x * spin y) / 2
  ∑ x : Fin 2, ∑ y : Fin 2,
    edge 4 x y * edge 0 x (tip 0) * edge 1 x (tip 1) * edge 2 y (tip 2) * edge 3 y (tip 3)

def positiveDistribution (p : Frequency) : Prop :=
  (∀ i, 0 < p i) ∧ (∑ i : PatternClass, p i) = 1

def inBox (f : Edges) : Prop := ∀ i, 0 ≤ f i ∧ f i ≤ 1
def interior (f : Edges) : Prop := ∀ i, 0 < f i ∧ f i < 1

def completeSupport (s : Split) (f : Edges) : Prop := ∀ p, 0 < probability s f p

def logLikelihood (p : Frequency) (s : Split) (f : Edges) : ℝ :=
  ∑ pattern : PatternClass, p pattern * Real.log (probability s f pattern)

/-- Under positive observed frequencies, incomplete-support candidates have log likelihood -∞. -/
def uniqueBoxMaximum (p : Frequency) (s : Split) (f : Edges) : Prop :=
  inBox f ∧ completeSupport s f ∧
  ∀ g : Edges, inBox g → completeSupport s g →
    logLikelihood p s g ≤ logLikelihood p s f ∧
      (logLikelihood p s g = logLikelihood p s f → g = f)

def weightsUV (p : Frequency) (s : Split) (u v : Fin 2) : ℝ :=
  ∑ a : PatternClass, if (parityTriple s a).1 = u ∧ (parityTriple s a).2.1 = v then p a else 0

def conditionalMean (p : Frequency) (s : Split) (u v : Fin 2) : ℝ :=
  (∑ a : PatternClass, if (parityTriple s a).1 = u ∧ (parityTriple s a).2.1 = v
      then p a * spin (parityTriple s a).2.2 else 0) / weightsUV p s u v

def meanU (p : Frequency) (s : Split) : ℝ :=
  ∑ a : PatternClass, p a * spin (parityTriple s a).1

def meanV (p : Frequency) (s : Split) : ℝ :=
  ∑ a : PatternClass, p a * spin (parityTriple s a).2.1

def meanUV (p : Frequency) (s : Split) : ℝ :=
  ∑ a : PatternClass, p a * spin (parityTriple s a).1 * spin (parityTriple s a).2.1

def rankResidual (p : Frequency) (s : Split) : ℝ :=
  let m := conditionalMean p s
  m 1 1 * m 0 0 - m 1 0 * m 0 1

def modelConditional (f : Edges) (u v : Fin 2) : ℝ :=
  f 4 * ((f 0 + spin u * f 1) / (1 + spin u * f 0 * f 1)) *
    ((f 2 + spin v * f 3) / (1 + spin v * f 2 * f 3))

def cherryDenom (r x : ℝ) : ℝ := (1+r)^2 - x^2 * (1-r)^2

def fittedFromMargins (p : Frequency) (s : Split) : Edges :=
  let r := meanU p s
  let v := meanV p s
  let m := conditionalMean p s
  let z := m 0 0
  let x := m 1 0 / z
  let y := m 0 1 / z
  let up := 2 * Real.sqrt (r / cherryDenom r x)
  let vp := 2 * Real.sqrt (v / cherryDenom v y)
  ![up/2 * (1+r+(1-r)*x), up/2 * (1+r-(1-r)*x),
    vp/2 * (1+v+(1-v)*y), vp/2 * (1+v-(1-v)*y), z/(up*vp)]

def lengths (f : Edges) : Edges := fun i => -Real.log (f i) / 2
def fidelities (t : Edges) : Edges := fun i => Real.exp (-2 * t i)

def unit (i : Fin 5) : Edges := fun j => if i = j then 1 else 0

def observedInformation (p : Frequency) (s : Split) (f : Edges) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => -(fderiv ℝ
    (fun t : Edges => fderiv ℝ (fun v : Edges => logLikelihood p s (fidelities v)) t (unit i))
    (lengths f) (unit j))

def lengthScore (s : Split) (f : Edges) (pat : PatternClass) (i : Fin 5) : ℝ :=
  fderiv ℝ (fun t : Edges => Real.log (probability s (fidelities t) pat)) (lengths f) (unit i)

def scoreProduct (p : Frequency) (s : Split) (f : Edges) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => ∑ pat : PatternClass, p pat * lengthScore s f pat i * lengthScore s f pat j

def detH (p : Frequency) (s : Split) (f : Edges) : ℝ := (observedInformation p s f).det
def detG (p : Frequency) (s : Split) (f : Edges) : ℝ := (scoreProduct p s f).det

def sandwichDet (p : Frequency) (s : Split) (f : Edges) : ℝ :=
  detG p s f / (detH p s f)^2

def witnessFidelity : Edges := ![9/10, 9/10, 2/5, 4/5, 2/5]

def witness (tau : ℝ) : Frequency := fun p =>
  let (u,v,w) := parityTriple .split12 p
  (1 + spin u * (81/100) + spin v * (8/25) + spin u * spin v * tau) *
    (1 + spin w * modelConditional witnessFidelity u v) / 8

def reversal (p : Frequency) : Prop :=
  ∃ fa fb : Edges, interior fa ∧ interior fb ∧
    uniqueBoxMaximum p .split12 fa ∧ uniqueBoxMaximum p .split13 fb ∧
    logLikelihood p .split13 fb < logLikelihood p .split12 fa ∧
    0 < detH p .split13 fb ∧ detH p .split13 fb < detH p .split12 fa ∧
    0 < detG p .split13 fb ∧ detG p .split13 fb < detG p .split12 fa ∧
    sandwichDet p .split12 fa < sandwichDet p .split13 fb

def normalizedCounts (n : PatternClass → ℕ) : Frequency :=
  fun p => (n p : ℝ) / ∑ q : PatternClass, (n q : ℝ)

def equalPendantOptimum (a n0 n : ℝ) : ℝ :=
  (1+a^2)^2 * (n0-n) / (4*a^2*(n0+n))

def equalPendantLog (a n0 n : ℝ) : ℝ :=
  let c := (1+a^2)^2
  n0 * Real.log (2*c*n0/(n0+n)) + n * Real.log (2*c*n/(n0+n)) -
    n * Real.log ((1-a^2)^2)

def equalPendantInfo (n0 n : ℝ) : ℝ := (n0-n)^2 * (1/n0+1/n)

end QuartetCurvatureChallenge
