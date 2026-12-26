import Mathlib

/-! Five labelled taxa, including all 15 binary and 11 unresolved topologies.
The representation uses a three-vertex internal path. Contracting its left/right
edge gives the one-cherry trees and the star. A contracted edge forces equal
hidden states and has change probability zero. Taxa are numbered 0,...,4 in Lean
and 1,...,5 in the paper. No likelihood or parsimony formula is assumed. -/

namespace BinaryNCM

abbrev Topology := Fin 26
abbrev Leaf := Fin 5
abbrev PairChar := Fin 10
abbrev EdgeParams := Fin 7 → ℝ

/-- Leaf order a,b,c,d,e: cherries ab and cd, middle leaf e before contraction. -/
def leafOrder (T : Topology) : Fin 5 → Leaf :=
  (![![0, 1, 2, 3, 4],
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
    ![1, 4, 2, 3, 0] ] : Fin 26 → Fin 5 → Leaf) T

/-- The first internal edge is present except in the star. -/
def leftActive (T : Topology) : Bool := decide (0 < T.val)

/-- The second internal edge is present exactly in the 15 binary topologies. -/
def rightActive (T : Topology) : Bool := decide (11 ≤ T.val)

/-- All rows use each taxon once. This finite certificate only checks the encoding. -/
theorem leafOrder_bijective : ∀ T, Function.Bijective (leafOrder T) := by decide

/-- The ten two-taxon state-1 sets, in lexicographic order. -/
def pairLeaves (c : PairChar) : Leaf × Leaf :=
  (![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] : Fin 10 → Leaf × Leaf) c

def character (c : PairChar) (x : Leaf) : Bool :=
  decide (x = (pairLeaves c).1 ∨ x = (pairLeaves c).2)

/-- Binary character indices corresponding to 12, 14, 24 and 34 in paper notation. -/
def p12 : PairChar := 0
def p14 : PairChar := 2
def p24 : PairChar := 5
def p34 : PairChar := 7

/-- T0 = cherries12,34; T1 = cherries12,35. -/
def mpTree : Topology := 11
def witnessTree : Topology := 12

def change (x y : Bool) : ℕ := if x = y then 0 else 1

/-- Score of a complete extension; 8 marks an illegal assignment across a contraction.
Every legal all-constant hidden assignment has score at most 5, so the marker cannot
be selected by minimization. -/
def extensionScore (T : Topology) (f : Leaf → Bool) (l m r : Bool) : ℕ :=
  if (leftActive T = false ∧ l ≠ m) ∨ (rightActive T = false ∧ m ≠ r) then 8
  else
    change l (f (leafOrder T 0)) + change l (f (leafOrder T 1)) +
    change r (f (leafOrder T 2)) + change r (f (leafOrder T 3)) +
    change m (f (leafOrder T 4)) + change l m + change m r

/-- Exhaustive minimum over the eight hidden assignments. -/
def parsimony (T : Topology) (c : PairChar) : ℕ :=
  let h := extensionScore T (character c)
  min (min (min (h false false false) (h false false true))
           (min (h false true false) (h false true true)))
      (min (min (h true false false) (h true false true))
           (min (h true true false) (h true true true)))

def triangleScore (T : Topology) : ℕ :=
  parsimony T p12 + parsimony T p14 + parsimony T p24

def totalScore (N : ℕ) (T : Topology) : ℕ :=
  N * triangleScore T + parsimony T p34

/-- Explicit Neyman two-state transition probability. -/
def trans (p : ℝ) (x y : Bool) : ℝ := if x = y then 1 - p else p

/-- Conditional probability of two leaves in one cherry, given the central state. -/
def branch (p q r : ℝ) (root a b : Bool) : ℝ :=
  (1-r) * (trans p root a * trans q root b) +
  r * (trans p (!root) a * trans q (!root) b)

/-- Pruning formula, with a uniform binary state at the central vertex. -/
noncomputable def siteProbability (T : Topology) (c : PairChar) (p : EdgeParams) : ℝ :=
  let f := character c
  let l := if leftActive T then p 5 else 0
  let r := if rightActive T then p 6 else 0
  (trans (p 4) false (f (leafOrder T 4)) *
      (branch (p 0) (p 1) l false (f (leafOrder T 0)) (f (leafOrder T 1)) *
       branch (p 2) (p 3) r false (f (leafOrder T 2)) (f (leafOrder T 3))) +
   trans (p 4) true (f (leafOrder T 4)) *
      (branch (p 0) (p 1) l true (f (leafOrder T 0)) (f (leafOrder T 1)) *
       branch (p 2) (p 3) r true (f (leafOrder T 2)) (f (leafOrder T 3)))) / 2

def Admissible (u : ℝ) (p : EdgeParams) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ u

/-- Every repeated column has its own seven parameters. -/
abbrev AlignmentParams (N : ℕ) := Fin N → Fin 3 → EdgeParams

def AdmissibleAlignment {N : ℕ} (u : ℝ)
    (p : AlignmentParams N) (last : EdgeParams) : Prop :=
  (∀ i j, Admissible u (p i j)) ∧ Admissible u last

noncomputable def blockProbability (T : Topology) (p : Fin 3 → EdgeParams) : ℝ :=
  siteProbability T p12 (p 0) * siteProbability T p14 (p 1) *
    siteProbability T p24 (p 2)

noncomputable def likelihood {N : ℕ} (T : Topology) (p : AlignmentParams N)
    (last : EdgeParams) : ℝ :=
  (∏ i : Fin N, blockProbability T (p i)) * siteProbability T p34 last

noncomputable def A (u : ℝ) : ℝ := u / 2
noncomputable def B (u : ℝ) : ℝ := u^2 / 2
def D (u : ℝ) : ℝ := u^2 * (1-u)^2
def bonus (u : ℝ) : ℝ := 2 * (1-u)^2

noncomputable def upperValue (N : ℕ) (u : ℝ) : ℝ := (A u * B u * B u)^N * A u

noncomputable def witnessValue (N : ℕ) (u : ℝ) : ℝ := (A u * D u * D u)^N * D u

/-- Equal to u * bonus(u)^(2N+1), in a form avoiding exponent rewrites. -/
def ratio (N : ℕ) (u : ℝ) : ℝ :=
  (u * bonus u) * (bonus u * bonus u)^N

def splitParams (u : ℝ) : EdgeParams := ![0, 0, 0, 0, 0, u, 0]
def middleLeftParams (u : ℝ) : EdgeParams := ![u, u, 0, 0, u, 0, u]
def middleRightParams (u : ℝ) : EdgeParams := ![0, 0, u, u, u, u, 0]

def witnessParams (N : ℕ) (u : ℝ) : AlignmentParams N :=
  fun _ j => (![splitParams u, middleLeftParams u, middleLeftParams u] :
    Fin 3 → EdgeParams) j

def witnessLast (u : ℝ) : EdgeParams := middleRightParams u

def crossFirstParams (u : ℝ) : EdgeParams := ![u, 0, 0, u, 0, 0, 0]
def crossSecondParams (u : ℝ) : EdgeParams := ![0, u, 0, u, 0, 0, 0]
def splitRightParams (u : ℝ) : EdgeParams := ![0, 0, 0, 0, 0, 0, u]

def mpParams (N : ℕ) (u : ℝ) : AlignmentParams N :=
  fun _ j => (![splitParams u, crossFirstParams u, crossSecondParams u] :
    Fin 3 → EdgeParams) j

def mpLast (u : ℝ) : EdgeParams := splitRightParams u

end BinaryNCM
