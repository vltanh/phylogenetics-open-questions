import Mathlib

/-!
The source model observes every vertex, has two states, and uses four independent
transition parameters. A `Tree` is rooted and full binary: every vertex has either
zero or two children. `Realizes` is the literal edge-count recursion for all binary
labelings; no independent-set representation or optimization conclusion is assumed.
-/
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace BinaryViterbi

inductive Tree where
  | leaf : Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq

namespace Tree

def nodes : Tree → ℕ
  | leaf => 1
  | fork a b => nodes a + nodes b + 1

def leaves : Tree → ℕ
  | leaf => 1
  | fork a b => leaves a + leaves b

/-- Turn every skeleton vertex into an internal vertex of the observed tree. -/
def complete : Tree → Tree
  | leaf => fork leaf leaf
  | fork a b => fork a.complete b.complete

end Tree

@[ext] structure Counts where
  b00 : ℕ
  b01 : ℕ
  b10 : ℕ
  b11 : ℕ
  deriving DecidableEq

namespace Counts

def zero : Counts := ⟨0, 0, 0, 0⟩
def add (x y : Counts) : Counts :=
  ⟨x.b00 + y.b00, x.b01 + y.b01, x.b10 + y.b10, x.b11 + y.b11⟩
def edge : Bool → Bool → Counts
  | false, false => ⟨1, 0, 0, 0⟩
  | false, true => ⟨0, 1, 0, 0⟩
  | true, false => ⟨0, 0, 1, 0⟩
  | true, true => ⟨0, 0, 0, 1⟩
def join (p a b : Bool) (x y : Counts) : Counts :=
  (x.add y).add ((edge p a).add (edge p b))
def total (x : Counts) : ℕ := x.b00 + x.b01 + x.b10 + x.b11
def point (x : Counts) : Fin 4 → ℝ := ![x.b00, x.b01, x.b10, x.b11]
def faceScore (q : ℝ) (x : Counts) : ℝ :=
  x.b01 + (1 - q / 2) * x.b10

def fullScore (n : ℕ) (q : ℝ) (x : Counts) : ℝ :=
  x.faceScore q - n * x.b11

end Counts

inductive Realizes : Tree → Bool → Counts → Prop where
  | leaf (p : Bool) : Realizes .leaf p Counts.zero
  | fork {a b : Tree} {p i j : Bool} {x y : Counts} :
      Realizes a i x → Realizes b j y →
      Realizes (.fork a b) p (Counts.join p i j x y)

def Supports (t : Tree) (x : Counts) : Prop := ∃ p, Realizes t p x

def pointSet (t : Tree) : Set (Fin 4 → ℝ) :=
  {v | ∃ x, Supports t x ∧ x.point = v}

def polytope (t : Tree) : Set (Fin 4 → ℝ) := convexHull ℝ (pointSet t)

/-- The exact maximum on the face with no `1 → 1` transition, root fixed. -/
def faceBest : Tree → Bool → ℝ → ℝ
  | .leaf, _, _ => 0
  | .fork a b, false, q =>
      max (faceBest a false q) (1 + faceBest a true q) +
      max (faceBest b false q) (1 + faceBest b true q)
  | .fork a b, true, q =>
      (1 - q / 2) + faceBest a false q +
      (1 - q / 2) + faceBest b false q

/-- Attached-skeleton recurrences; the external parent edge counts in root degree. -/
def attached : Tree → ℝ → ℝ × ℝ
  | .leaf, q => (0, 1 - q)
  | .fork a b, q =>
      (max (attached a q).1 (attached a q).2 +
       max (attached b q).1 (attached b q).2,
       3 - q + (attached a q).1 + (attached b q).1)

def best (t : Tree) (q : ℝ) : ℝ := max (attached t q).1 (attached t q).2

def rootedBest (t : Tree) (q : ℝ) : ℝ :=
  max (attached t q).1 ((attached t q).2 - 1)

def hinge (m : ℕ) (q : ℝ) : ℝ := max 0 (1 - m * q)

/-- All leaves of `evenGadget j` have even depth, and its size is linear in `j`. -/
def evenGadget : ℕ → Tree
  | 0 => .leaf
  | j + 1 => .fork (.fork (evenGadget j) .leaf) (.fork .leaf .leaf)

def oddGadget (j : ℕ) : Tree := .fork (evenGadget j) (evenGadget j)

def gadget (J j : ℕ) : Tree := .fork (evenGadget j) (oddGadget J)

/-- A left comb with gadget leaves numbered `1,...,k`; `k=0` is unused. -/
def comb (J : ℕ) : ℕ → Tree
  | 0 => .leaf
  | 1 => gadget J 1
  | k + 2 => .fork (comb J (k + 1)) (gadget J (k + 2))

def skeleton (k : ℕ) : Tree := comb (k + 1) k

def construction (k : ℕ) : Tree := (skeleton k).complete

/-- Coefficient of the affine part of the support function. -/
def coeff (k : ℕ) : ℕ := 5 * k * k + 6 * k + k / 2

def parityLoss (k : ℕ) : ℕ := if k % 2 = 0 then 1 else 0

def midpoint (r : ℕ) : ℝ := 1 / (2 * r + 2)
def lowerEnd (r : ℕ) : ℝ := 1 / (2 * r + 3)
def upperEnd (r : ℕ) : ℝ := 1 / (2 * r + 1)

def intercept (k r : ℕ) : ℝ :=
  (construction k).leaves + 3 * (coeff k : ℝ) - parityLoss k + r

def slopeSize (k r : ℕ) : ℝ := coeff k + (r : ℝ) * (r + 2)


def hingeSum (k : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, hinge (2 * j + 3) q

def prefixScore (J k : ℕ) (q : ℝ) : ℝ :=
  (k * k + 2 * k + 4 * J * k : ℕ) * (3 - q) + hingeSum k q

end BinaryViterbi
-- END SHARED DEFINITIONS
