module

public import ThreeStateBlocks.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open scoped Matrix

namespace ThreeStateBlocks

def changeProb (t : ℝ) := 3/4 * (1 - Real.exp (-4*t/3))

def timeOf (p : ℝ) := -3/4 * Real.log (1-4*p/3)

def leave (x : ℝ) := 1 - Real.exp (-x)

def elapsed (x : ℝ) := -Real.log (1-x)

structure Source where
  len : ℝ
  rate : ℝ
  extent : ℝ
  low : ℝ
  high : ℝ
  w : ℝ

namespace Source

def valid (s : Source) : Prop :=
  0 < s.len ∧ 0 < s.rate ∧ 0 < s.extent ∧ 0 ≤ s.low ∧ s.low < s.high ∧ 0 < s.w ∧ s.w < 1

def z (s : Source) := s.rate * s.len
def u (s : Source) := s.z / (Real.exp (s.z * s.extent) - 1)

def params (s : Source) : Params ℝ :=
  ⟨leave s.z, leave s.u, s.w, ![changeProb s.len, changeProb s.low, changeProb s.high]⟩

end Source

def decode (z : Params ℝ) : Source :=
  ⟨timeOf (z.p 0), elapsed z.a / timeOf (z.p 0),
    Real.log (1 + elapsed z.a / elapsed z.b) / elapsed z.a,
    timeOf (z.p 1), timeOf (z.p 2), z.w⟩

def wordFactor (ys : List Bool) : ℝ := ((3:ℝ)⁻¹) ^ (ys.count true)

variable {n : ℕ}

def letter (p : Vec ℝ n) (y : Bool) (i : Fin n) : ℝ :=
  if y then p i / 3 else 1 - p i

def letterStep (P : Mat ℝ n) (p x : Vec ℝ n) (y : Bool) :=
  x ᵥ* (P * Matrix.diagonal (letter p y))

def endpoint (pi : Vec ℝ n) (P : Mat ℝ n) (p : Vec ℝ n) (ys : List Bool) :=
  ∑ i, ys.foldl (letterStep P p) pi i

def runs (P : Mat ℝ n) (p : Vec ℝ n) (k : ℕ) :=
  (P * Matrix.diagonal (letter p false)) ^ k * P

def priorMean {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → ℝ) :=
  ∑ i, w i * f i

end ThreeStateBlocks
