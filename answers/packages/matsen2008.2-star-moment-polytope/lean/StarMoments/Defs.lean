module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace StarMoments

open scoped BigOperators

def pairCount (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) - 1)

def fourCount (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3)

def raySlope (k : ℕ) : ℝ := ((k : ℝ) - 2) * ((k : ℝ) - 3)

def edgeSlope (m : ℕ) : ℝ := 2 * ((m : ℝ) - 1) * ((m : ℝ) - 2)

def edgeOffset (m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) + 1)

/-- Finite mixtures of the actual cardinality vertices of the star polytope.
The coordinates count ordered pairs and ordered quadruples. -/
def InProjection (n : ℕ) (X Y : ℝ) : Prop :=
  ∃ r : ℕ, ∃ w : Fin r → ℝ, ∃ k : Fin r → ℕ,
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, k i ≤ n) ∧
    X = ∑ i, w i * pairCount (k i) ∧
    Y = ∑ i, w i * fourCount (k i)

/-- The explicit X bounds are redundant in the projected halfspace test. -/
def Halfspaces (n : ℕ) (X Y : ℝ) : Prop :=
  0 ≤ X ∧ X ≤ pairCount n ∧ 0 ≤ Y ∧ Y ≤ raySlope n * X ∧
    ∀ m : ℕ, 3 ≤ m → m < n → edgeSlope m * X - edgeOffset m ≤ Y

/-- The certificate places any unused weight at the zero vertex. -/
structure FanCertificate (n : ℕ) (X Y : ℝ) where
  m : ℕ
  lower : 3 ≤ m
  upper : m < n
  a : ℝ
  b : ℝ
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  total_le : a + b ≤ 1
  pair_eq : X = a * pairCount m + b * pairCount (m + 1)
  four_eq : Y = a * fourCount m + b * fourCount (m + 1)

def leftWeight (m : ℕ) (X Y : ℝ) : ℝ :=
  (raySlope (m + 1) * X - Y) /
    (pairCount m * (raySlope (m + 1) - raySlope m))

def rightWeight (m : ℕ) (X Y : ℝ) : ℝ :=
  (Y - raySlope m * X) /
    (pairCount (m + 1) * (raySlope (m + 1) - raySlope m))

/-- The variables x and y are the averaged pair and fourth Fourier coordinates. -/
def NormalizedProjection (n : ℕ) (x y : ℝ) : Prop :=
  InProjection n (pairCount n * x) (fourCount n * y)

/-- The flat profile has pair coordinate x and zero higher even coordinates.
In the reduced model its feasibility is this zero-fourth-moment slice. -/
def FlatFeasible (n : ℕ) (x : ℝ) : Prop :=
  InProjection n (pairCount n * x) 0

def hiddenParameter (n : ℕ) : ℝ :=
  6 / (((n : ℝ) - 1) * ((n : ℝ) - 2))

/-- Numerator of the explicit degree-two Walsh density on n signs.
For a sign vector, s is its integer spin sum. -/
def densityNumerator (n : ℕ) (x s : ℝ) : ℝ :=
  1 - (n : ℝ) * x / 2 + x * s ^ 2 / 2

def sign (b : Bool) : ℚ := if b then -1 else 1

def fiveMass (z : Fin 5 → Bool) : ℚ :=
  let h : ℕ := ∑ i, if z i then 1 else 0
  if h = 0 ∨ h = 5 then 25 / 160
  else if h = 1 ∨ h = 4 then 9 / 160 else 1 / 160

def fiveMoment (A : Finset (Fin 5)) : ℚ :=
  ∑ z : Fin 5 → Bool, fiveMass z * ∏ i ∈ A, sign (z i)

def realSign (b : Bool) : ℝ := if b then -1 else 1

def character {n : ℕ} (A : Finset (Fin n)) (z : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if i ∈ A then realSign (z i) else 1

def fourier {n : ℕ} (p : (Fin n → Bool) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ z, p z * character A z

def pairCharacter {n : ℕ} (i j : Fin n) (z : Fin n → Bool) : ℝ :=
  if i = j then 1 else character {i, j} z

def degreeTwoDensity (n : ℕ) (x : ℝ) (z : Fin n → Bool) : ℝ :=
  ((1 - (n : ℝ) * x / 2) * character ∅ z +
    (x / 2) * ∑ i : Fin n, ∑ j : Fin n, pairCharacter i j z) / 2 ^ n

def flatProfile {n : ℕ} (x : ℝ) (A : Finset (Fin n)) : ℝ :=
  if A = ∅ then 1 else if A.card = 2 then x else 0

def endpointProfile {n : ℕ} (S A : Finset (Fin n)) : ℝ :=
  if Even A.card then if A ⊆ S then 1 else 0 else 0

/-- Full Fourier-coordinate definition of the closed CFN star-mixture polytope. -/
def InStar (n : ℕ) (q : Finset (Fin n) → ℝ) : Prop :=
  ∃ w0 : ℝ, ∃ support : Finset (Finset (Fin n)), ∃ w : Finset (Fin n) → ℝ,
    0 ≤ w0 ∧ (∀ S ∈ support, 0 ≤ w S) ∧ w0 + ∑ S ∈ support, w S = 1 ∧
    ∀ A, q A = w0 * (if A = ∅ then 1 else 0) +
      ∑ S ∈ support, w S * endpointProfile S A

def restrictProfile {n k : ℕ} (f : Fin k ↪ Fin n)
    (q : Finset (Fin n) → ℝ) (A : Finset (Fin k)) : ℝ := q (A.map f)

def marginal {n k : ℕ} (f : Fin k ↪ Fin n)
    (p : (Fin n → Bool) → ℝ) (z : Fin k → Bool) : ℝ :=
  ∑ y : Fin n → Bool, if (fun i => y (f i)) = z then p y else 0

end StarMoments
