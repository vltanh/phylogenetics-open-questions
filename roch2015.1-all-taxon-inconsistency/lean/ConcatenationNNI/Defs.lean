module

public import Mathlib

/-! Definitions used by the independent Palomar challenge. Leaves are distinct occurrences
in an ordered binary tree. The enumeration `data` independently assigns each occurrence 0 or 1;
it carries both the root Fitch set and the actual number of Fitch unions. -/

@[expose] public section

noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ConcatenationNNI

inductive Tree where
  | tip
  | join (left right : Tree)
  deriving DecidableEq, Repr

def leaves : Tree → ℕ
  | .tip => 1
  | .join L R => leaves L + leaves R

inductive State where
  | zero
  | one
  | both
  deriving DecidableEq, Repr

def mergeState : State → State → State
  | .zero, .one => .both
  | .one, .zero => .both
  | .both, s => s
  | s, .both => s
  | s, _ => s

def increment : State → State → ℕ
  | .zero, .one => 1
  | .one, .zero => 1
  | _, _ => 0

structure Summary where
  state : State
  cost : ℕ
  deriving DecidableEq, Repr

def mergeSummary (x y : Summary) : Summary :=
  ⟨mergeState x.state y.state, x.cost + y.cost + increment x.state y.state⟩

abbrev Sample := Summary × ℝ

def blend (x y : Sample) : Sample :=
  (mergeSummary x.1 y.1, x.2 * y.2)

/-- Exhaustive independent leaf assignments. `p` is the weight of 1 and `q` the weight of 0.
At `q=1-p`, for `p∈[0,1]`, these are the exact Bernoulli probabilities of all characters. -/
def data : Tree → ℝ → ℝ → List Sample
  | .tip, p, q => [(⟨.zero, 0⟩, q), (⟨.one, 0⟩, p)]
  | .join L R, p, q =>
      (data L p q).flatMap fun x => (data R p q).map (blend x)

structure Stats where
  a : ℝ
  b : ℝ
  c : ℝ
  mean : ℝ
  deriving Repr

def statsZero : Stats := ⟨0, 0, 0, 0⟩

def statsAdd (s t : Stats) : Stats :=
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.mean + t.mean⟩

def mass (s : Stats) : ℝ := s.a + s.b + s.c

def atom (x : Sample) : Stats :=
  ⟨if x.1.state = .zero then x.2 else 0,
   if x.1.state = .one then x.2 else 0,
   if x.1.state = .both then x.2 else 0,
   (x.1.cost : ℝ) * x.2⟩

def sumStats : List Sample → Stats
  | [] => statsZero
  | x :: xs => statsAdd (atom x) (sumStats xs)

/-- The mean formula retains mass factors, so the recurrence also works for unnormalized
weights and makes no independence assumption between a subtree's root state and its cost. -/
def mergeStats (s t : Stats) : Stats :=
  ⟨s.a * t.a + s.a * t.c + s.c * t.a,
   s.b * t.b + s.b * t.c + s.c * t.b,
   s.a * t.b + s.b * t.a + s.c * t.c,
   s.mean * mass t + mass s * t.mean + s.a * t.b + s.b * t.a⟩

def stats : Tree → ℝ → ℝ → Stats
  | .tip, p, q => ⟨q, p, 0, 0⟩
  | .join L R, p, q => mergeStats (stats L p q) (stats R p q)

/-- `A,B` remove the forced factors `q,p` from the singleton probabilities. -/
structure Profile where
  A : ℝ
  B : ℝ
  C : ℝ

def profile : Tree → ℝ → ℝ → Profile
  | .tip, _, _ => ⟨1, 1, 0⟩
  | .join L R, p, q =>
      let x := profile L p q
      let y := profile R p q
      ⟨q * x.A * y.A + x.A * y.C + x.C * y.A,
       p * x.B * y.B + x.B * y.C + x.C * y.B,
       p * q * (x.A * y.B + x.B * y.A) + x.C * y.C⟩

def AB_CD (A B C D : Tree) : Tree := .join (.join A B) (.join C D)

def AC_BD (A B C D : Tree) : Tree := .join (.join A C) (.join B D)

def better (C D : Tree) : Tree := AB_CD .tip .tip C D

def worse (C D : Tree) : Tree := AC_BD .tip .tip C D

/-- Difference in exact Bernoulli expected Fitch scores, worse minus better. -/
def bernoulliGap (C D : Tree) (p : ℝ) : ℝ :=
  (sumStats (data (worse C D) p (1-p))).mean -
  (sumStats (data (better C D) p (1-p))).mean

def gapDensity (C D : Tree) (p : ℝ) : ℝ :=
  p * (1-p) / 2 *
    ((profile C p (1-p)).A - (profile C p (1-p)).B) *
    ((profile D p (1-p)).A - (profile D p (1-p)).B)

/-- The first-order Ewens gap, represented by its beta integral. The connection with the
coalescent's Ewens sampling formula is cited background, not an axiom of this project. -/
def firstOrderGap (C D : Tree) : ℝ := ∫ p in (0 : ℝ)..1, gapDensity C D p

def comb : ℕ → Tree
  | 0 => .tip
  | k+1 => .join .tip (comb k)

end ConcatenationNNI
-- END SHARED DEFINITIONS
