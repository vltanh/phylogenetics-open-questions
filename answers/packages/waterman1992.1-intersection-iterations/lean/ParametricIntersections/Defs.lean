module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic
@[expose] public noncomputable section
namespace ParametricIntersections

structure Counts where
  «matches» : ℕ
  mismatches : ℕ
  indels : ℕ

/-- All letters of the two supplied substrings are consumed. -/
inductive TraceCounts {α : Type*} : List α → List α → Counts → Prop where
  | empty : TraceCounts [] [] ⟨0, 0, 0⟩
  | matchStep (a : α) {as bs : List α} {c : Counts} (tail : TraceCounts as bs c) :
      TraceCounts (a :: as) (a :: bs) ⟨c.«matches» + 1, c.mismatches, c.indels⟩
  | mismatchStep {a b : α} {as bs : List α} {c : Counts} (different : a ≠ b)
      (tail : TraceCounts as bs c) :
      TraceCounts (a :: as) (b :: bs) ⟨c.«matches», c.mismatches + 1, c.indels⟩
  | deleteStep (a : α) {as bs : List α} {c : Counts} (tail : TraceCounts as bs c) :
      TraceCounts (a :: as) bs ⟨c.«matches», c.mismatches, c.indels + 1⟩
  | insertStep (b : α) {as bs : List α} {c : Counts} (tail : TraceCounts as bs c) :
      TraceCounts as (b :: bs) ⟨c.«matches», c.mismatches, c.indels + 1⟩

/-- A local path consumes a contiguous substring of each input. -/
def localCounts {α : Type*} (a b : List α) : Set Counts :=
  {c | ∃ ap am atail bp bm btail : List α,
    a = ap ++ am ++ atail ∧ b = bp ++ bm ++ btail ∧ TraceCounts am bm c}

structure Direction where
  x : ℤ
  y : ℤ

def Direction.bounded (d : Direction) (n : ℕ) : Prop :=
  d.x.natAbs ≤ n ∧ d.y.natAbs ≤ n

structure Point where
  x : ℚ
  y : ℚ

structure ScaledPoint where
  numer : Direction
  denom : ℕ

def ScaledPoint.point (p : ScaledPoint) : Point :=
  ⟨(p.numer.x : ℚ) / p.denom, (p.numer.y : ℚ) / p.denom⟩

def ScaledPoint.bounded (p : ScaledPoint) (n : ℕ) : Prop :=
  0 < p.denom ∧ p.denom ≤ 2 * n ^ 2 ∧ p.numer.bounded (2 * n ^ 2)

def Counts.score (f : Counts) (p : Point) : ℚ :=
  (f.«matches» : ℚ) - (f.mismatches : ℚ) * p.x - (f.indels : ℚ) * p.y

def Counts.gradientDiff (f ref : Counts) (d : Direction) : ℤ :=
  ((ref.mismatches : ℤ) - (f.mismatches : ℤ)) * d.x +
  ((ref.indels : ℤ) - (f.indels : ℤ)) * d.y

def Optimal (s : Set Counts) (ref : Counts) (p : Point) : Prop :=
  ref ∈ s ∧ ∀ f ∈ s, f.score p ≤ ref.score p

def tight (s : Set Counts) (ref : Counts) (p : Point) : Set Counts :=
  {f ∈ s | f.score p = ref.score p}

/-- Integer affine form x ↦ b*x-a. -/
structure Form where
  a : ℤ
  b : ℤ

def Form.eval (f : Form) (x : ℚ) : ℚ :=
  (f.b : ℚ) * x - (f.a : ℚ)

def Form.root (f : Form) : ℚ :=
  (f.a : ℚ) / (f.b : ℚ)

/-- A sequence of q + 1 positive evaluations starting at the first competitor's intersection. -/
structure PositiveRun (s : Set Form) (q : ℕ) where
  point : ℕ → ℚ
  selected : ℕ → Form
  first : ∃ f ∈ s, 0 < f.b ∧ point 0 = f.root
  wins : ∀ j ≤ q, selected j ∈ s ∧ 0 < (selected j).b ∧
    0 < (selected j).eval (point j) ∧ ∀ f ∈ s, f.eval (point j) ≤ (selected j).eval (point j)
  next : ∀ j < q, point (j + 1) = (selected j).root

def rayForms (s : Set Counts) (ref : Counts) (p : ScaledPoint) (u : Direction) : Set Form :=
  (fun f : Counts => Form.mk
    ((p.denom : ℤ) * ((ref.«matches» : ℤ) - (f.«matches» : ℤ)) -
      f.gradientDiff ref p.numer)
    ((p.denom : ℤ) * f.gradientDiff ref u)) '' s

def angleForms (s : Set Counts) (ref : Counts) (p : Point) (d w : Direction) : Set Form :=
  (fun f : Counts => Form.mk (-(f.gradientDiff ref w)) (-(f.gradientDiff ref d))) '' tight s ref p

def signedRightAngle (d w : Direction) : Prop :=
  (w.x = -d.y ∧ w.y = d.x) ∨ (w.x = d.y ∧ w.y = -d.x)

/-- A genuine corner in the chosen side of the incoming ray, in slope coordinates. -/
def AngleChart (s : Set Counts) (ref : Counts) (p : Point) (d w : Direction) : Prop :=
  Optimal s ref p ∧ (d.x ≠ 0 ∨ d.y ≠ 0) ∧ signedRightAngle d w ∧
    (∀ f ∈ tight s ref p, f.gradientDiff ref d ≤ 0) ∧
    (∀ f ∈ tight s ref p, f.gradientDiff ref d = 0 → f.gradientDiff ref w ≤ 0) ∧
    ∃ f ∈ tight s ref p, f.gradientDiff ref d < 0

/-- Boundary of the interval in which all forms are at most zero. -/
def RayEnd (s : Set Form) (τ : ℚ) : Prop :=
  0 ≤ τ ∧ ∀ x : ℚ, 0 ≤ x → ((∀ f ∈ s, f.eval x ≤ 0) ↔ x ≤ τ)

def AngleEnd (s : Set Form) (τ : ℚ) : Prop :=
  ∀ x : ℚ, (∀ f ∈ s, f.eval x ≤ 0) ↔ x ≤ τ

def Form.potential (f : Form) (x : ℚ) := f.b * f.eval x

def advance (p : Point) (u : Direction) (x : ℚ) : Point :=
  ⟨p.x + u.x*x, p.y + u.y*x⟩

def sizeBound (N : ℕ) (c : Counts) : Prop :=
  c.«matches» ≤ N ∧ c.mismatches ≤ N ∧ c.indels ≤ N

def Form.cross (f g : Form) := g.b * f.a - g.a * f.b

def Far {s : Set Form} {q : ℕ} (r : PositiveRun s q) : Prop :=
  ∃ f ∈ s, 0 < f.b ∧ r.point 0 = f.root ∧ ∀ g ∈ s, g.b ≤ f.b

def Spacing (s : Set Form) (δ D : ℕ) : Prop :=
  0 < δ ∧ ∀ f ∈ s, ∀ g ∈ s, 0 < f.cross g →
    (δ:ℤ) ≤ f.cross g ∧ f.cross g ≤ (δ:ℤ) * D

inductive Symbol where
  | A | B | C | X | Y | Z
  deriving DecidableEq

abbrev Word := List Symbol

def blockX (L s t : ℕ) (W : Word) :=
  List.replicate L Symbol.A ++ List.replicate (s+t) Symbol.X ++ W

def blockY (L s : ℕ) (W : Word) :=
  List.replicate L Symbol.A ++ List.replicate s Symbol.Y ++ W

def price (p : Point) := min p.x (2*p.y)

def blockValue (p : Point) (r s t : ℕ) : ℚ :=
  r - s*price p - t*min p.y (1+price p)

def tilt (h l : ℤ) : ℤ := l*(h-l)

inductive Halves : ℤ → ℕ → Prop where
  | stop : Halves 1 0
  | next {h l : ℤ} {q : ℕ} (big : 2 ≤ h)
      (maximizes : ∀ j : ℤ, 0 ≤ j → j ≤ h → tilt h j ≤ tilt h l)
      (rest : Halves l q) : Halves h (q+1)

def strip (K R j e : ℤ) (p : Point) : ℚ :=
  2*(R:ℚ)+3*(K:ℚ)^2-2*(K:ℚ)*j-(j:ℚ)^2+e*(K+(j:ℚ)) -
    2*(K:ℚ)*e*p.x - 4*(K:ℚ)*((K:ℚ)-j)*p.y

def stripPoint (K i h : ℤ) : Point :=
  ⟨((K:ℚ)+i)/(2*(K:ℚ)), (2*(K:ℚ)+2*i+h-1)/(4*(K:ℚ))⟩

def fan (j : ℤ) (d : Direction) : ℤ := -j*d.x-j^2*d.y

end ParametricIntersections
