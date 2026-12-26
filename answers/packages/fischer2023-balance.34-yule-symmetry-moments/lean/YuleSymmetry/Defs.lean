module
/- The canonical tree and labelling definitions are adapted from the companion package,
   commit 6d7b88a6a39edc263b0543400cf017fb90519945, Apache-2.0. -/
public import Mathlib

public noncomputable section
namespace YuleSymmetry
open scoped BigOperators
open Classical

inductive Shape where
  | leaf
  | fork (l r : Shape)
deriving DecidableEq

def Shape.size : Shape → ℕ
  | .leaf => 1
  | .fork l r => l.size + r.size

def Shape.unorderedIso : Shape → Shape → Prop
  | .leaf, .leaf => True
  | .fork l r, .fork a b =>
      (l.unorderedIso a ∧ r.unorderedIso b) ∨ (l.unorderedIso b ∧ r.unorderedIso a)
  | _, _ => False

/-- Unordered binary shapes have equal codes exactly when they are isomorphic. -/
def Shape.code : Shape → ℕ
  | .leaf => 0
  | .fork l r => Nat.pair (min l.code r.code) (max l.code r.code) + 1

def Shape.join (l r : Shape) : Shape :=
  if l.code ≤ r.code then .fork l r else .fork r l

def Shape.sym : Shape → ℕ
  | .leaf => 0
  | .fork l r => l.sym + r.sym + if l.code = r.code then 1 else 0

def shapes : ℕ → Finset Shape
  | 0 => ∅
  | 1 => {.leaf}
  | n + 2 =>
    Finset.univ.biUnion fun i : Fin (n + 1) =>
      ((shapes (i.val + 1)).product (shapes (n + 1 - i.val))).image
        fun p => Shape.join p.1 p.2
termination_by n => n
decreasing_by all_goals omega

/-- Grow at one leaf, retaining multiplicities from distinct leaf choices. -/
def Shape.grow : Shape → List Shape
  | .leaf => [.fork .leaf .leaf]
  | .fork l r => (l.grow.map fun x => Shape.join x r) ++ (r.grow.map fun y => Shape.join l y)

def histories : ℕ → List Shape
  | 0 => []
  | n+1 => if n = 0 then [.leaf] else (histories n).flatMap Shape.grow

def historyCount (n : ℕ) (s : Shape) : ℕ := (histories n).count s
def sni (t : Shape) : ℕ := t.size - 1 - t.sym
def mass (q n k : ℕ) : ℤ :=
  ∑ t ∈ shapes n, (historyCount n t : ℤ)^q * (t.sym : ℤ)^k

def yule (n : ℕ) (f : Shape → ℝ) : ℝ :=
  ((histories n).map f).sum / (histories n).length
def pda (n : ℕ) (f : Shape → ℝ) : ℝ :=
  (∑ t ∈ shapes n, (1/2 : ℝ)^t.sym * f t) / ∑ t ∈ shapes n, (1/2 : ℝ)^t.sym

def muN (n : ℕ) : ℝ := yule n fun t => (sni t : ℝ)
def varN (n : ℕ) : ℝ := yule n fun t => ((sni t : ℝ) - muN n)^2

def coeff (n i : ℕ) : ℤ := Nat.choose (n-2) (i-1)
def step (f : ℕ → ℕ → ℕ → ℤ) (q n k : ℕ) : ℤ :=
  2^(q-1) * (∑ i ∈ Finset.Icc 1 (n-1), coeff n i ^ q *
    ∑ l ∈ Finset.range (k+1), (k.choose l : ℤ) * f q i l * f q (n-i) (k-l)) +
    if 2 ∣ n then coeff n (n/2) ^ q *
      ((∑ l ∈ Finset.range (k+1), (k.choose l : ℤ) * 2^l * f (2*q) (n/2) l) -
        2^(q-1+k) * f (2*q) (n/2) k) else 0

def eval : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | fuel+1, q, n, k =>
    if n = 0 then 0 else if n = 1 then (if k = 0 then 1 else 0)
    else step (eval fuel) q n k

def row (n k : ℕ) : ℝ := eval n 1 n k

def rootToll (n : ℕ) : ℝ :=
  if 2 ≤ n ∧ 2 ∣ n then
    (mass 2 (n/2) 0 : ℝ) / (((n : ℝ)-1) * ((n/2-1).factorial : ℝ)^2) else 0
def meanTerm (k : ℕ) : ℝ := 2 * rootToll k / ((k : ℝ) * (k+1 : ℝ))
def symSlope : ℝ := ∑' k, meanTerm k

/-- Count four-leaf fringes with unequal-sized children at every strict ancestor. -/
def Shape.protectedFour : Shape → ℕ
  | .leaf => 0
  | .fork l r => if l.size+r.size = 4 then 1 else
    if l.size = r.size then 0 else l.protectedFour + r.protectedFour

def normalCDF (x : ℝ) : ℝ :=
  ∫ y in Set.Iic x, Real.exp (-(y^2)/2) / Real.sqrt (2*Real.pi)
def yuleError (n : ℕ) : ℝ := yule n (fun s => if 3*sni s < 2*n then 0 else 1)
def pdaError (n : ℕ) : ℝ := pda n (fun s => if 3*sni s < 2*n then 1 else 0)

/-- Count levels and ordered split visits weighted for dyadic powering. -/
def weightedVisits (j N : ℕ) : ℕ :=
  if N = 0 then 0 else
    (j+1) * (∑ n ∈ Finset.Icc 1 N, (n-1)) + weightedVisits (j+1) (N/2)
termination_by N
decreasing_by omega

end YuleSymmetry
