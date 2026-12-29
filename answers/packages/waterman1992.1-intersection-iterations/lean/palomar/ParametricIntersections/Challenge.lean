module

public import Mathlib

/-! Exact integer iteration bounds for the two parametric alignment searches. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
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
  (Int.ofNat ref.mismatches - Int.ofNat f.mismatches) * d.x +
  (Int.ofNat ref.indels - Int.ofNat f.indels) * d.y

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
    ((p.denom : ℤ) * (Int.ofNat ref.«matches» - Int.ofNat f.«matches») -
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

end ParametricIntersections
-- END SHARED DEFINITIONS

namespace ParametricIntersectionsChallenge

open ParametricIntersections

/-- Lemma 1: a positive Newton run of q+1 evaluations with bounded integer coefficients. -/
theorem integer_run_bound (s : Set Form) (A B q : ℕ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hs : s.Finite) (hzero : Form.mk 0 0 ∈ s)
    (hsize : ∀ f ∈ s, f.a.natAbs ≤ A ∧ f.b.natAbs ≤ B)
    (run : PositiveRun s q) :
    4 ^ q ≤ A * B ^ 2 * (B + 1) := by
  sorry

/-- Theorem 2: the positive evaluations to locate the next vertex on a line. -/
theorem ray_run_bound {α : Type*} (a b : List α) (ref : Counts) (p : ScaledPoint)
    (u : Direction) (q : ℕ)
    (hopt : Optimal (localCounts a b) ref p.point)
    (hp : p.bounded (1 + a.length + b.length))
    (hu : u.bounded (1 + a.length + b.length)) (hne : u.x ≠ 0 ∨ u.y ≠ 0)
    (run : PositiveRun (rayForms (localCounts a b) ref p u) q) :
    4 ^ q ≤ 480 * (1 + a.length + b.length) ^ 15 := by
  sorry

/-- Theorem 2, endpoint assertion for the alignment-change case. -/
theorem ray_endpoint {α : Type*} (a b : List α) (ref : Counts) (p : ScaledPoint)
    (u : Direction) (hopt : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom)
    (hex : ∃ f ∈ rayForms (localCounts a b) ref p u, 0 < f.b) :
    ∃ f ∈ rayForms (localCounts a b) ref p u,
      0 < f.b ∧ RayEnd (rayForms (localCounts a b) ref p u) f.root := by
  sorry

/-- Theorem 2, the reference stays optimal when no relative slope is positive. -/
theorem ray_without_competitor {α : Type*} (a b : List α) (ref : Counts)
    (p : ScaledPoint) (u : Direction) (hopt : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom)
    (hno : ∀ f ∈ rayForms (localCounts a b) ref p u, f.b ≤ 0) :
    ∀ x : ℚ, 0 ≤ x → ∀ f ∈ rayForms (localCounts a b) ref p u, f.eval x ≤ 0 := by
  sorry

/-- Theorem 3: the positive evaluations to locate the next edge at a corner. -/
theorem angle_run_bound {α : Type*} (a b : List α) (ref : Counts) (p : Point)
    (d w : Direction) (q : ℕ)
    (hchart : AngleChart (localCounts a b) ref p d w)
    (hd : d.bounded (1 + a.length + b.length))
    (run : PositiveRun (angleForms (localCounts a b) ref p d w) q) :
    4 ^ q ≤ 24 * (1 + a.length + b.length) ^ 8 := by
  sorry

/-- Theorem 3, endpoint assertion in the ray chart w-x*d. -/
theorem angle_endpoint {α : Type*} (a b : List α) (ref : Counts) (p : Point)
    (d w : Direction) (hchart : AngleChart (localCounts a b) ref p d w) :
    ∃ f ∈ angleForms (localCounts a b) ref p d w,
      0 < f.b ∧ AngleEnd (angleForms (localCounts a b) ref p d w) f.root := by
  sorry

end ParametricIntersectionsChallenge
