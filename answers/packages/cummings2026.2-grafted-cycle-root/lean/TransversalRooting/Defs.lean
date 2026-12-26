module

public import Mathlib

@[expose] public noncomputable section

namespace TransversalRooting

def clockwise {m : ℕ} (a b : Fin m) : ℕ :=
  (b.val + m - a.val) % m

def separatesOnClockwiseArc {m : ℕ} (a b x : Fin m) : Prop :=
  0 < clockwise a x ∧ clockwise a x ≤ clockwise a b

def sameProjectedArc {m : ℕ} (panel : Finset (Fin m)) (a b : Fin m) : Prop :=
  ¬ (∃ u ∈ panel, separatesOnClockwiseArc a b u) ∨
    ¬ (∃ v ∈ panel, ¬ separatesOnClockwiseArc a b v)

def balancedCut (length j : ℕ) : ℕ := j * length / min 5 length

def attenuation (length : ℝ) : ℝ := Real.exp (-6 * length)


/-- Affine coordinates of one reading order of the five-cycle. -/
structure Slice where
  s : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  f : ℝ
  k : ℝ
  g : ℝ
  w : ℝ

/-- Arguments are indexed from 1 in Table 1 order. -/
def coordinates (u : ℕ → ℝ) : Slice :=
  ⟨18*(u 10 - u 11),
    3*u 10 - 3*u 11 - 3*u 15 + 9*u 6 + 6*u 8 + 3*u 9,
    3*u 10 + 3*u 15 + 3*u 3 + 3*u 6 + 3*u 8,
    u 1 + 2*u 13 + 4*u 15 + 2*u 3 - 6*u 6 - u 8 - 2*u 9,
    3*u 10 - 3*u 11 - 3*u 15 + 12*u 6 + 6*u 8,
    3*u 13 + 3*u 15 - 3*u 6 - 3*u 9,
    -15*u 10 + 15*u 11 + 15*u 15,
    -3*u 10 + 3*u 11 + 15*u 15,
    15*u 10 - 15*u 11 + 15*u 15⟩

/-- In a noncentral model use the orientation with nonzero contrast.
For a pendant root the second coordinate is its sixth-power attenuation. -/
def readSide (q : Slice) : ℕ × ℝ :=
  if q.s = 0 then (6, 0)
  else if q.s < 0 then (1, q.w/q.g)
  else
    let y := (q.d - q.a) / (q.b - 1)
    let n := q.a - y
    let t := q.c + n
    let x := (q.f + n) / t
    if n < q.b*t*x^3 then (4, 0)
    else if q.b*t*x^3 < n then (5, 0)
    else (0, q.k / (q.b*x^3*(t + q.b^2*x^3*y)))

def reverseIndex (i : ℕ) : ℕ := if i < 4 then 3-i else 12-i

def readBoth (q r : Slice) : ℕ × ℝ :=
  if q.s = 0 then (reverseIndex (readSide r).1, (readSide r).2) else readSide q

/-- Coordinates shared by positive-contrast models. -/
def PositiveRow (q : Slice) (b t y n x : ℝ) : Prop :=
  q.a = n + y ∧ q.b = b ∧ q.c = t - n ∧ q.d = n + b*y ∧ q.f = t*x - n

end TransversalRooting
