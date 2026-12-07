module
public import Mathlib
@[expose] public noncomputable section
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

open Polynomial Finset

/-- The half-excess spectrum of slot placements by height and offset. -/
def slotSpectrum : ℕ → ℕ → Polynomial ℚ
  | 0, s => if s ≤ 1 then 1 else 0
  | _+1, 0 => 1
  | h+1, 1 => C (2^(h+1))
  | h+1, s+2 => 2 * slotSpectrum h (s+2) +
      ∑ a ∈ Ico 1 (s+2), X ^ extra a (s+2-a) * slotSpectrum h a * slotSpectrum h (s+2-a)

end LabelledColless
