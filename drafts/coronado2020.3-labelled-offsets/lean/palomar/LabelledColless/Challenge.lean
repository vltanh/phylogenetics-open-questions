module
public import Mathlib
public noncomputable section
namespace LabelledColless

inductive Tree (α : Type) where
| leaf (label : α)
| fork (left right : Tree α)
deriving DecidableEq
variable {α : Type}

def leaves : Tree α → ℕ
| .leaf _ => 1
| .fork l r => leaves l + leaves r

def colless : Tree α → ℕ
| .leaf _ => 0
| .fork l r => colless l + colless r + Nat.dist (leaves l) (leaves r)

def sackin : Tree α → ℕ
| .leaf _ => 0
| .fork l r => sackin l + sackin r + leaves l + leaves r

def erase : Tree α → Tree Unit
| .leaf _ => .leaf ()
| .fork l r => .fork (erase l) (erase r)

def optimal (score : Tree Unit → ℕ) (t : Tree Unit) :=
  ∀ u : Tree Unit, leaves u = leaves t → score t ≤ score u

def minColless (n : ℕ) := sInf {c : ℕ | ∃ t : Tree Unit, leaves t = n ∧ colless t = c}

def labels : Tree α → List α
| .leaf a => [a]
| .fork l r => labels l ++ labels r

/-- Unique plane representative of a leaf-labelled unordered tree. -/
def canonical {n : ℕ} : Tree (Fin n) → Prop
| .leaf _ => True
| .fork l r => canonical l ∧ canonical r ∧ ∃ v ∈ labels l, ∀ w ∈ labels r, v < w

def labelled {n : ℕ} (t : Tree (Fin n)) := canonical t ∧ (labels t).Nodup ∧ ∀ a, a ∈ labels t

def planeCount (n : ℕ) :=
  Set.ncard {t : Tree Unit | leaves t = n ∧ optimal colless t}
def labelCount (n : ℕ) :=
  Set.ncard {t : Tree (Fin n) | labelled t ∧ optimal colless (erase t)}
def planeBand (n d : ℕ) :=
  Set.ncard {t : Tree Unit | leaves t = n ∧ optimal sackin t ∧ colless t = minColless n + 2*d}
def labelBand (n d : ℕ) :=
  Set.ncard {t : Tree (Fin n) | labelled t ∧ optimal sackin (erase t) ∧
    colless (erase t) = minColless n + 2*d}

def splitOK (n a : ℕ) :=
  minColless a + minColless (n-a) + Nat.dist a (n-a) = minColless n
def bitsum (s : ℕ) := ∑ i ∈ Finset.range s, (Nat.digits 2 i).sum
def extra (a b : ℕ) := bitsum (a+b) - (bitsum a + bitsum b + min a b)

abbrev BPoly := Polynomial (Polynomial ℚ)
def specAt (p : BPoly) (x : ℚ) := p.eval (Polynomial.C x)
def coefAt (p : BPoly) (x : ℚ) (d : ℕ) := (specAt p x).coeff d
def addRHS (P : ℕ → BPoly) (s : ℕ) : BPoly :=
  ∑ a ∈ Finset.Ico 1 s,
    Polynomial.C (Polynomial.X ^ extra a (s-a)) * P a * P (s-a)

def goodPolys (P : ℕ → BPoly) : Prop :=
  P 0 = 1 ∧ P 1 = Polynomial.X ∧ ∀ s, 2 ≤ s →
    specAt (P s) 1 = 0 ∧
    (P s).comp (2 * Polynomial.X) - 2 * P s = addRHS P s

def density (P : ℕ → BPoly) (s d : ℕ) : ℚ := s.factorial * ((P s).coeff s).coeff d
def finiteMass (h s d : ℕ) : ℚ := (planeBand (2^h+s) d : ℚ) / (Nat.choose (2^h) s : ℚ)
def tv (P : ℕ → BPoly) (h s : ℕ) : ℚ :=
  (∑ d ∈ Finset.range (bitsum s+1), |finiteMass h s d - density P s d|)/2

end LabelledColless

namespace LabelledCollessChallenge
open LabelledColless Filter Topology
open scoped BigOperators

theorem labelledRoot (n : ℕ) (h : 2 ≤ n) : planeCount n =
    ∑ a ∈ Finset.Ico 1 n, if splitOK n a then planeCount a * planeCount (n-a) else 0 := by
  sorry

theorem planeLabelTransport (n : ℕ) (hn : 0 < n) :
    2^(n-1) * labelCount n = n.factorial * planeCount n ∧
      ∀ d, 2^(n-1) * labelBand n d = n.factorial * planeBand n d := by
  sorry

theorem uniquePolynomials : ∃! P : ℕ → BPoly, goodPolys P := by
  sorry

theorem planeSpectrum (P : ℕ → BPoly) (hp : goodPolys P) (s h d : ℕ) :
    (P s).natDegree ≤ s ∧
      coefAt (P s) (2^h) d =
        if s ≤ 2^h then (planeBand (2^h+s) d : ℚ) else 0 := by
  sorry

theorem optimumFormula (P : ℕ → BPoly) (hp : goodPolys P) (h s : ℕ) (hs : s ≤ 2^h) :
    (labelCount (2^h+s) : ℚ) =
      ((2^h+s).factorial : ℚ) * coefAt (P s) (2^h) 0 / 2^(2^h+s-1) := by
  sorry

theorem reflection (h s d : ℕ) (hs : s ≤ 2^h) :
    planeBand (2^h+s) d = planeBand (2^(h+1)-s) d := by
  sorry

theorem densityDistribution (P : ℕ → BPoly) (hp : goodPolys P) (s : ℕ) (hs : 0 < s) :
    (∀ d, 0 ≤ density P s d ∧ (bitsum s < d → density P s d = 0)) ∧
      (∑ d ∈ Finset.range (bitsum s+1), density P s d) = 1 ∧
      0 < density P s 0 ∧ (density P s 0 = 1 ↔ s ≤ 3) := by
  sorry

theorem approximation (P : ℕ → BPoly) (hp : goodPolys P) (h s : ℕ)
    (hs : 0 < s) (fits : s ≤ 2^h) :
    tv P h s ≤ 1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ∧
      1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ≤ (s.choose 2 : ℚ)/2^h := by
  sorry

theorem offsetFour (P : ℕ → BPoly) (hp : goodPolys P) (h : ℕ) (fits : 2 ≤ h) :
    density P 4 0 = 3/7 ∧ finiteMass h 4 0 = 3/7 + 4/(7*((2:ℚ)^h-3)) := by
  sorry
end LabelledCollessChallenge
