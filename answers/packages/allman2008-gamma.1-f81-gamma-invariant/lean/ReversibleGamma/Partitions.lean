module

public import ReversibleGamma.Defs

@[expose] public noncomputable section

namespace ReversibleGamma

open Finset
abbrev Part := Fin 15
abbrev Leaf := Fin 4

/-- Each leaf maps to the first leaf in its block. -/
def rep : Part → Leaf → Leaf :=
  ![![0, 1, 2, 3],
    ![0, 0, 2, 3],
    ![0, 1, 0, 3],
    ![0, 1, 1, 3],
    ![0, 1, 2, 0],
    ![0, 1, 2, 1],
    ![0, 1, 2, 2],
    ![0, 0, 0, 3],
    ![0, 0, 2, 0],
    ![0, 0, 2, 2],
    ![0, 1, 0, 0],
    ![0, 1, 0, 1],
    ![0, 1, 1, 0],
    ![0, 1, 1, 1],
    ![0, 0, 0, 0]]

/-- The exact cluster-partition weights from the connectivity moments,
by Möbius inversion on the four-element partition lattice. -/
def exactWeights (m : Part → ℝ) : Part → ℝ :=
  ![m 0 - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 + 2 * m 7 + 2 * m 8 + m 9 + 2 * m 10 + m 11 + m 12 + 2 * m 13 - 6 * m 14,
    m 1 - m 7 - m 8 - m 9 + 2 * m 14,
    m 2 - m 7 - m 10 - m 11 + 2 * m 14,
    m 3 - m 7 - m 12 - m 13 + 2 * m 14,
    m 4 - m 8 - m 10 - m 12 + 2 * m 14,
    m 5 - m 8 - m 11 - m 13 + 2 * m 14,
    m 6 - m 9 - m 10 - m 13 + 2 * m 14,
    m 7 - m 14,
    m 8 - m 14,
    m 9 - m 14,
    m 10 - m 14,
    m 11 - m 14,
    m 12 - m 14,
    m 13 - m 14,
    m 14]

/-- Summation over all coarsenings. -/
def cumulative (m : Part → ℝ) : Part → ℝ :=
  ![m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 + m 8 + m 9 + m 10 + m 11 + m 12 + m 13 + m 14,
    m 1 + m 7 + m 8 + m 9 + m 14,
    m 2 + m 7 + m 10 + m 11 + m 14,
    m 3 + m 7 + m 12 + m 13 + m 14,
    m 4 + m 8 + m 10 + m 12 + m 14,
    m 5 + m 8 + m 11 + m 13 + m 14,
    m 6 + m 9 + m 10 + m 13 + m 14,
    m 7 + m 14,
    m 8 + m 14,
    m 9 + m 14,
    m 10 + m 14,
    m 11 + m 14,
    m 12 + m 14,
    m 13 + m 14,
    m 14]

inductive Split | ab | ac | ad deriving DecidableEq, Fintype

/-- Reindex the partition into the canonical local split order. -/
def localPart : Split → Part → Part
  | .ab => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  | .ac => ![0, 2, 1, 3, 4, 6, 5, 7, 10, 11, 8, 9, 12, 13, 14]
  | .ad => ![0, 4, 2, 6, 1, 5, 3, 10, 8, 12, 7, 11, 9, 13, 14]

/-- Length of the union of the minimal subtrees joining the blocks. -/
def forestLength (g : Geometry) : Part → ℝ :=
  ![0,
    g.a+g.b,
    g.a+g.c+g.e,
    g.b+g.c+g.e,
    g.a+g.d+g.e,
    g.b+g.d+g.e,
    g.c+g.d,
    g.a+g.b+g.c+g.e,
    g.a+g.b+g.d+g.e,
    g.a+g.b+g.c+g.d,
    g.a+g.c+g.d+g.e,
    g.a+g.b+g.c+g.d+g.e,
    g.a+g.b+g.c+g.d+g.e,
    g.b+g.c+g.d+g.e,
    g.a+g.b+g.c+g.d+g.e]

/-- The split's two-cherry partition, in global coordinates. -/
def displayedPart (s : Split) : Part := localPart s 9

noncomputable def moments (r : Rates) (g : Geometry) (s : Split) (i : Part) :=
  survival r.p r.shape (forestLength g (localPart s i))

/-- A star uses the first split as its unique encoding. -/
def Canonical (g : Geometry) (s : Split) := g.e = 0 → s = .ab

section Colors
variable {S : Type*} [DecidableEq S]

def copied (x y : S) : ℝ := if x = y then 1 else 0

/-- One independent draw per cluster. Leaves in the same cluster must agree. -/
def colorKernel (π : S → ℝ) (j : Part) (x : Leaf → S) :=
  ∏ l : Leaf, if rep j l = l then π (x l) else copied (x l) (x (rep j l))

noncomputable def colorMix (π : S → ℝ) (w : Part → ℝ) (x : Leaf → S) :=
  ∑ j, w j * colorKernel π j x

/-- The marginalized site-pattern map, with shared frequencies for the
variable and invariant classes. -/
noncomputable def siteLaw (π : S → ℝ) (r : Rates) (g : Geometry) (s : Split) :=
  colorMix π (exactWeights (moments r g s))

end Colors

/-- Deleting edge i separates these leaves from their complement. -/
def shore : Fin 5 → Leaf → Bool := ![fun l => l == 0, fun l => l == 1,
  fun l => l == 2, fun l => l == 3, fun l => decide (l < 2)]

/-- A block requires an edge exactly when it contains leaves on both shores. -/
def required (j : Part) (i : Fin 5) : Bool :=
  decide (∃ l : Leaf, shore i l ≠ shore i (rep j l))

/-- A true partition k connects every block demanded by partition j. -/
def refines (j k : Part) : Bool := decide (∀ l, rep k l = rep k (rep j l))

section
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The added mass on constant patterns is p times the difference of the
invariant-class and variable-class frequencies. -/
noncomputable def separateLaw (π η : S → ℝ) (r : Rates) (g : Geometry) (s : Split) (x : Leaf → S) :=
  siteLaw π r g s x + if ∀ l, x l = x 0 then r.p * (η (x 0) - π (x 0)) else 0

/-- The off-diagonal joint probability of any fixed distinct pair of states at
leaves at scaled distance d. An invariant site contributes zero. -/
noncomputable def pairOff (π : S → ℝ) (r : Rates) (x y : S) (d : ℝ) :=
  (1-survival r.p r.shape d) * (π x * π y)

end

end ReversibleGamma
