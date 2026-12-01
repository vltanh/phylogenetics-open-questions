module

public import Mathlib

/-! # Bounded no-common-mechanism likelihood on all five-taxon topologies

Source-reviewed proof draft. No Lean build or kernel audit has been run.
Taxa 0,1,2,3,4 are a,b,c,d,e. A binary five-taxon tree has two cherries and a
singleton; contracting either or both internal edges gives the remaining
11 topologies. The table lists each of the resulting 26 labelled topologies once.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace BinaryNCM

open scoped BigOperators

abbrev Taxon := Fin 5
abbrev Topology := Fin 26
abbrev Character := Taxon → Bool
abbrev Params := Fin 7 → ℝ
abbrev Hidden := Fin 8
abbrev Vertex := Fin 128

/-- Positions 0,1 form the left cherry, 2,3 the right, and 4 is the singleton. -/
def tips : Topology → Fin 5 → Taxon := ![
  ![0, 1, 2, 3, 4],
  ![0, 1, 2, 4, 3],
  ![0, 1, 3, 4, 2],
  ![0, 2, 1, 3, 4],
  ![0, 2, 1, 4, 3],
  ![0, 2, 3, 4, 1],
  ![0, 3, 1, 2, 4],
  ![0, 3, 1, 4, 2],
  ![0, 3, 2, 4, 1],
  ![0, 4, 1, 2, 3],
  ![0, 4, 1, 3, 2],
  ![0, 4, 2, 3, 1],
  ![1, 2, 3, 4, 0],
  ![1, 3, 2, 4, 0],
  ![1, 4, 2, 3, 0],
  ![0, 1, 2, 3, 4],
  ![0, 2, 1, 3, 4],
  ![0, 3, 1, 2, 4],
  ![0, 4, 1, 2, 3],
  ![1, 2, 0, 3, 4],
  ![1, 3, 0, 2, 4],
  ![1, 4, 0, 2, 3],
  ![2, 3, 0, 1, 4],
  ![2, 4, 0, 1, 3],
  ![3, 4, 0, 1, 2],
  ![0, 1, 2, 3, 4]
]

/-- For topologies 15--24 only the left internal edge is present. -/
def leftActive (t : Topology) : Bool := decide (t.val < 25)
def rightActive (t : Topology) : Bool := decide (t.val < 15)

def leftRate (t : Topology) (p : Params) : ℝ := if leftActive t then p 5 else 0
def rightRate (t : Topology) (p : Params) : ℝ := if rightActive t then p 6 else 0

def bit (s : Hidden) (i : ℕ) : Bool := s.val.testBit i

def pairChar (a b : Taxon) : Character := fun x => decide (x = a ∨ x = b)

def pattern : Fin 4 → Character :=
  ![pairChar 0 1, pairChar 0 3, pairChar 1 3, pairChar 2 3]

/-- The two-state symmetric transition probability. -/
def transition (p : ℝ) (x y : Bool) : ℝ := if x = y then 1 - p else p

/-- Conditional probability of the observed and internal states, without the root factor.
The internal states are left, right, central; contracted edges have probability zero. -/
def term (t : Topology) (f : Character) (p : Params) (s : Hidden) : ℝ :=
  transition (p 0) (bit s 0) (f (tips t 0)) *
  transition (p 1) (bit s 0) (f (tips t 1)) *
  transition (p 2) (bit s 1) (f (tips t 2)) *
  transition (p 3) (bit s 1) (f (tips t 3)) *
  transition (p 4) (bit s 2) (f (tips t 4)) *
  transition (leftRate t p) (bit s 0) (bit s 2) *
  transition (rightRate t p) (bit s 1) (bit s 2)

/-- The actual hidden-state Markov sum; the root has the uniform distribution. -/
noncomputable def probability (t : Topology) (f : Character) (p : Params) : ℝ :=
  (1 / 2) * ∑ s : Hidden, term t f p s

def InBox (u : ℝ) (p : Params) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ u

def corner (u : ℝ) (v : Vertex) : Params :=
  fun i => if v.val.testBit i.val then u else 0

/-- A finite maximum. `continuous_maximum` proves its equivalence to unrestricted
continuous optimization over the whole edge-parameter box. -/
noncomputable def siteML (u : ℝ) (t : Topology) (f : Character) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v : Vertex => probability t f (corner u v))

/-- The no-common-mechanism profile likelihood for (B+1)ab + B ad + B bd + cd. -/
noncomputable def profile (u : ℝ) (B : ℕ) (t : Topology) : ℝ :=
  siteML u t (pattern 0) ^ (B + 1) *
  siteML u t (pattern 1) ^ B *
  siteML u t (pattern 2) ^ B *
  siteML u t (pattern 3)

def IsML (u : ℝ) (B : ℕ) (t : Topology) : Prop :=
  ∀ s, profile u B s ≤ profile u B t

def mutation (x y : Bool) : ℕ := if x = y then 0 else 1

/-- Eight is a sentinel larger than any feasible five-leaf extension cost.
A contracted edge forces its endpoints to have the same state. -/
def changes (t : Topology) (f : Character) (s : Hidden) : ℕ :=
  if ((!leftActive t) && (bit s 0 != bit s 2)) ||
     ((!rightActive t) && (bit s 1 != bit s 2)) then 8 else
  mutation (bit s 0) (f (tips t 0)) +
  mutation (bit s 0) (f (tips t 1)) +
  mutation (bit s 1) (f (tips t 2)) +
  mutation (bit s 1) (f (tips t 3)) +
  mutation (bit s 2) (f (tips t 4)) +
  (if leftActive t then mutation (bit s 0) (bit s 2) else 0) +
  (if rightActive t then mutation (bit s 1) (bit s 2) else 0)

def siteScore (t : Topology) (f : Character) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s : Hidden => changes t f s)

def dataScore (B : ℕ) (t : Topology) : ℕ :=
  (B + 1) * siteScore t (pattern 0) + B * siteScore t (pattern 1) +
  B * siteScore t (pattern 2) + siteScore t (pattern 3)

def IsMP (B : ℕ) (t : Topology) : Prop := ∀ s, dataScore B t ≤ dataScore B s

def boost (u : ℝ) : ℝ := 2 * (1 - u) ^ 2

noncomputable def cherryValue (u : ℝ) : ℝ := u / 2
noncomputable def crossValue (u : ℝ) : ℝ := u ^ 2 / 2
def singletonValue (u : ℝ) : ℝ := u ^ 2 * (1 - u) ^ 2

noncomputable def baseLikelihood (u : ℝ) (B : ℕ) : ℝ :=
  cherryValue u ^ (B + 2) * crossValue u ^ (2 * B)

noncomputable def alternativeLower (u : ℝ) (B : ℕ) : ℝ :=
  cherryValue u ^ (B + 1) * singletonValue u ^ (2 * B + 1)

end BinaryNCM
-- END SHARED DEFINITIONS
