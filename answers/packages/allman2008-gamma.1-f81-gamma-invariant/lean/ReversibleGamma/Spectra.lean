module

public import ReversibleGamma.Defs

@[expose] public noncomputable section

namespace ReversibleGamma

/-- Laplace readings at a pair of proportional arguments. -/
def ratePair (r : Rates) (B x : ℝ) :=
  (survival r.p r.shape x, survival r.p r.shape (B*x))

/-- Inner product in the stationary distribution. -/
def weight {Ω : Type*} [Fintype Ω] (π f g : Ω → ℝ) : ℝ :=
  ∑ x, π x * f x * g x

/-- Projection away from the constant function. -/
def centered {Ω : Type*} [Fintype Ω] (π f g : Ω → ℝ) : Ω → ℝ :=
  fun x => f x * g x - weight π f g

/-- The repeated-space part of a squared mode in the diagonalizing basis. -/
def rest {Ω : Type*} (w f : Ω → ℝ) (b : ℝ) : Ω → ℝ :=
  fun x => f x ^ 2 - 1 - b * w x

/-- Bounds from a tied cherry at the short distance of a resolved two-distance quartet.
Lengths include the reciprocal shape. The two nonconstant rates are m and n. -/
structure Fork where
  a : ℝ
  b : ℝ
  e : ℝ
  r : ℝ
  m : ℝ
  n : ℝ
  ar : 0 ≤ a
  br : r ≤ b
  order : a ≤ b
  bridge : 0 < e
  pos : 0 < r
  upper : b ≤ e+r
  mpos : 0 < m
  npos : 0 < n
  distinct : m ≠ n

def Fork.long (t : Fork) := t.b+t.e+t.r
def Fork.h (t : Fork) := t.m*t.r
def Fork.H (t : Fork) := t.n*t.r
def Fork.Z (t : Fork) := t.m*t.long
def Fork.W (t : Fork) := t.n*t.long
def Fork.P (t : Fork) := t.m*(t.a+t.b)+t.n*(t.e+t.r)
def Fork.Q (t : Fork) := t.n*(t.a+t.b)+t.m*(t.e+t.r)
def Fork.T (t : Fork) := t.m*(t.a+t.e+t.r)+t.n*t.b

/-- Readings obtained by cancelling the common nonzero products of mode coefficients.
ρ and κ are the coefficients of w and z in the square of z. -/
def forkData (ρ κ : ℝ) (r : Rates) (t : Fork) :=
  let L := survival r.p r.shape
  (L (2*t.h), L (2*t.H), L t.Z, L t.W, L (t.Z+t.H),
    κ * L (t.W+t.H), ρ * L (t.W+t.h), L t.P, ρ * L (t.P+t.h),
    if κ = 0 then (L t.Q, L (t.Q+t.H)) else (0,0),
    if ρ = 0 then (L t.T, L (t.T+t.H)) else (0,0))

/-- Probabilities on a symmetric binary quartet with within-cherry argument x
and between-cherry argument 2x, in the sign basis. -/
def signs (r : Rates) (x : ℝ) (i j k l : ℝ) :=
  (1 + (i*j+k*l)*survival r.p r.shape x +
    ((i+j)*(k+l)+i*j*k*l)*survival r.p r.shape (2*x))/16

/-- A tripod probability expanded by the partition of the three leaves. -/
def tripodCell {Ω : Type*} [DecidableEq Ω] (π : Ω → ℝ) (r : Rates) (x : ℝ) (i j k : Ω) :=
  let a := survival r.p r.shape (2*x)
  let b := survival r.p r.shape (3*x)
  b * (if i = j ∧ j = k then π i else 0) +
    (a-b) * ((if i = j then π i * π k else 0) + (if i = k then π i * π j else 0)
      + (if j = k then π i * π j else 0)) +
    (1-3*a+2*b)*π i*π j*π k

end ReversibleGamma
