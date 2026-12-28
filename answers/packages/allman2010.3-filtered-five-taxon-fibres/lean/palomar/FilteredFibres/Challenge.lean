module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace FilteredFibres

structure Params where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  u : ℝ
  v : ℝ

def Interior (p : Params) : Prop :=
  0 < p.a ∧ p.a < 1 ∧ 0 < p.b ∧ p.b < 1 ∧
  0 < p.c ∧ p.c < 1 ∧ 0 < p.d ∧ p.d < 1 ∧
  0 < p.e ∧ p.e < 1 ∧ 0 < p.u ∧ p.u < 1 ∧ 0 < p.v ∧ p.v < 1

def Symmetric (p : Params) : Prop := p.a = p.b ∧ p.d = p.e

abbrev Pattern := Fin 5 → Bool

def transition (q : ℝ) (s t : Bool) : ℝ :=
  if s = t then (1 + q) / 2 else (1 - q) / 2

/-- The actual Markov tree probability, summed over all three hidden states. -/
def probability (p : Params) (z : Pattern) : ℝ :=
  ∑ r : Bool, ∑ l : Bool, ∑ h : Bool,
    (1 / 2 : ℝ) * transition p.u r l * transition p.v r h *
    transition p.c r (z 2) * transition p.a l (z 0) *
    transition p.b l (z 1) * transition p.d h (z 3) * transition p.e h (z 4)

def informative (z : Pattern) : Bool :=
  decide ((Finset.univ.filter fun i => z i).card = 2 ∨
    (Finset.univ.filter fun i => z i).card = 3)

def mass (p : Params) : ℝ :=
  ∑ z : Pattern, if informative z then probability p z else 0

/-- Conditional probability of a labelled binary informative pattern. -/
def filtered (p : Params) (z : Pattern) : ℝ :=
  if informative z then probability p z / mass p else 0

/-- The ten unordered minority pairs, in lexicographic order. -/
def pairPattern : Fin 10 → Pattern
  | 0 => ![true, true, false, false, false]
  | 1 => ![true, false, true, false, false]
  | 2 => ![true, false, false, true, false]
  | 3 => ![true, false, false, false, true]
  | 4 => ![false, true, true, false, false]
  | 5 => ![false, true, false, true, false]
  | 6 => ![false, true, false, false, true]
  | 7 => ![false, false, true, true, false]
  | 8 => ![false, false, true, false, true]
  | 9 => ![false, false, false, true, true]

def complement (z : Pattern) : Pattern := fun i => !(z i)

/-- Five monomial coordinates on the doubly symmetric submodel. -/
structure Coords where
  X : ℝ
  Y : ℝ
  A : ℝ
  B : ℝ
  C : ℝ

def coords (p : Params) : Coords :=
  ⟨p.a ^ 2, p.d ^ 2, p.a * p.u * p.c, p.d * p.v * p.c,
    p.a * p.d * p.u * p.v⟩

/-- Exactly the inequalities for a unique interior symmetric CFN realization. -/
def Admissible (q : Coords) : Prop :=
  0 < q.X ∧ q.X < 1 ∧ 0 < q.Y ∧ q.Y < 1 ∧
  0 < q.A ∧ 0 < q.B ∧ 0 < q.C ∧
  q.A * q.B < q.C ∧ q.A * q.C < q.X * q.B ∧
  q.B * q.C < q.Y * q.A

def realize (q : Coords) : Params :=
  let k := Real.sqrt (q.A * q.C / q.B)
  ⟨Real.sqrt q.X, Real.sqrt q.X, q.A / k, Real.sqrt q.Y,
    Real.sqrt q.Y, k / Real.sqrt q.X, q.C / (k * Real.sqrt q.Y)⟩

/-- Thirty-two times the probability of a representative two-one pattern. -/
def amplitude (q : Coords) : Fin 5 → ℝ :=
  ![(1 + q.X) * (1 + q.Y) - 4 * q.C - 2 * q.A * (1 + q.Y) + 2 * q.B * (1 + q.X),
    (1 - q.X) * (1 + q.Y - 2 * q.B),
    (1 - q.X) * (1 - q.Y),
    (1 - q.Y) * (1 + q.X - 2 * q.A),
    (1 + q.X) * (1 + q.Y) - 4 * q.C + 2 * q.A * (1 + q.Y) - 2 * q.B * (1 + q.X)]

def patternClass : Fin 10 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | 9 => 4

def cross (q : Coords) : ℝ := (1 - q.X) * (1 - q.Y)
def U (q : Coords) : ℝ := (1 + q.X) / (1 - q.X)
def V (q : Coords) : ℝ := (1 + q.Y) / (1 - q.Y)

structure Data where
  R : ℝ
  S : ℝ
  D : ℝ
  H : ℝ

/-- Four scale-free statistics, hence functions of the filtered distribution. -/
def data (q : Coords) : Data :=
  ⟨amplitude q 1 / cross q, amplitude q 3 / cross q,
    (amplitude q 0 - amplitude q 4) / (2 * cross q),
    (amplitude q 0 + amplitude q 4) / (2 * cross q)⟩

def lineV (b : Data) (t : ℝ) : ℝ := (b.D + b.R * t) / b.S

/-- Coordinates with prescribed scale-free statistics except their linear relation. -/
def chart (b : Data) (t w : ℝ) : Coords :=
  ⟨(t - 1) / (t + 1), (w - 1) / (w + 1),
    (t - b.S) / (t + 1), (w - b.R) / (w + 1),
    (t * w - b.H) / ((t + 1) * (w + 1))⟩

/-- The complete rational fibre, parameterized by the transformed first cherry. -/
def fibre (b : Data) (t : ℝ) : Coords := chart b t (lineV b t)

def FibreDomain (b : Data) (t : ℝ) : Prop :=
  1 < t ∧ 1 < lineV b t ∧ Admissible (fibre b t)

def witnessA : Params := ⟨2/5, 2/5, 1/2, 2/5, 2/5, 1/5, 1/5⟩
def witnessB : Params := ⟨1/2, 1/2, 2/5, 1/2, 1/2, 5/7, 5/7⟩

end FilteredFibres
-- END SHARED DEFINITIONS

namespace FilteredFibresChallenge

open FilteredFibres

theorem pruning_table (p : Params) (hs : Symmetric p) (i : Fin 10) :
    probability p (pairPattern i) = amplitude (coords p) (patternClass i) / 32 := by
  sorry

theorem complete_ambient_fibre {p q : Params} (hp : Interior p) (hq : Interior q)
    (hs : Symmetric p) (heq : filtered p = filtered q) :
    Symmetric q ∧ q = realize (fibre (data (coords p)) (U (coords q))) ∧
      FibreDomain (data (coords p)) (U (coords q)) := by
  sorry

theorem fibre_realizations {p : Params} (hp : Interior p) (hs : Symmetric p)
    (t : ℝ) (ht : FibreDomain (data (coords p)) t) :
    Interior (realize (fibre (data (coords p)) t)) ∧
    Symmetric (realize (fibre (data (coords p)) t)) ∧
    filtered (realize (fibre (data (coords p)) t)) = filtered p ∧
    U (coords (realize (fibre (data (coords p)) t))) = t := by
  sorry

theorem interval_of_indistinguishable_parameters {p : Params}
    (hp : Interior p) (hs : Symmetric p) :
    ∃ l u : ℝ, l < U (coords p) ∧ U (coords p) < u ∧
      ∀ t : ℝ, l < t → t < u →
        Interior (realize (fibre (data (coords p)) t)) ∧
        Symmetric (realize (fibre (data (coords p)) t)) ∧
        filtered (realize (fibre (data (coords p)) t)) = filtered p ∧
        U (coords (realize (fibre (data (coords p)) t))) = t := by
  sorry

theorem interior_nonidentifiable {p : Params} (hp : Interior p) (hs : Symmetric p) :
    ∃ q : Params, Interior q ∧ Symmetric q ∧ q ≠ p ∧ filtered q = filtered p := by
  sorry

theorem exact_rational_witness : witnessA ≠ witnessB ∧
    filtered witnessA = filtered witnessB ∧
    probability witnessA (pairPattern 2) ≠ probability witnessB (pairPattern 2) := by
  sorry

end FilteredFibresChallenge
