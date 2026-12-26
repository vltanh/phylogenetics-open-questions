import Mathlib

/-! Canonical definitions. The Palomar Challenge receives this block verbatim. -/
namespace NormalizedSP

def crossCost {R : Type*} (d : R → R → ℕ) (xs ys : List R) : ℕ :=
  (xs.map fun x => (ys.map (d x)).sum).sum

def pairCost {R : Type*} (d : R → R → ℕ) : List R → ℕ
  | [] => 0
  | x :: xs => (xs.map (d x)).sum + pairCost d xs

def discrete {A : Type*} [DecidableEq A] (a b : A) : ℕ := if a = b then 0 else 1

def columnCost {A : Type*} [DecidableEq A] (c : List A) : ℕ :=
  pairCost discrete c

def Nonconstant {A : Type*} (c : List A) : Prop :=
  ∃ x ∈ c, ∃ y ∈ c, x ≠ y

def hamming {A : Type*} [DecidableEq A] {n : ℕ}
    (a b : Fin n → A) : ℕ := ∑ i, discrete (a i) (b i)

/-- Each duplicate class is replaced by copies of one of its existing rows. -/
inductive Synchronized {R : Type*} : List (List R) → List R → Prop
  | nil : Synchronized [] []
  | cons {g : List R} {gs : List (List R)} {x : R} {ys : List R}
      (hx : x ∈ g) (hrest : Synchronized gs ys) :
      Synchronized (g :: gs) (List.replicate g.length x ++ ys)

def mass (ws : List ℕ) : ℕ := ws.sum

def interMass : List ℕ → ℕ
  | [] => 0
  | w :: ws => w * ws.sum + interMass ws

def expand {R : Type*} : List (ℕ × R) → List R
  | [] => []
  | (w, x) :: xs => List.replicate w x ++ expand xs

def weightedCost {R : Type*} (d : R → R → ℕ) : List (ℕ × R) → ℕ
  | [] => 0
  | (w, x) :: xs =>
      w * (xs.map fun z => z.1 * d x z.2).sum + weightedCost d xs

/-- A two-row projection of a lattice move; the two bits record advancement. -/
structure DriftStep where
  left : ℕ
  right : ℕ
  cost : ℕ

def drift (xs : List DriftStep) : ℤ :=
  (xs.map fun x => (x.left : ℤ) - x.right).sum

def traceCost (xs : List DriftStep) : ℕ := (xs.map DriftStep.cost).sum

def LegalStep (m : ℕ) (s : DriftStep) : Prop :=
  s.left ≤ 1 ∧ s.right ≤ 1 ∧ (s.left ≠ s.right → m - 1 ≤ s.cost)

def best (cap : ℕ) : List ℕ → ℕ
  | [] => cap
  | x :: xs => min x (best cap xs)

/-- A finite transition graph. In the application its states are banded prefixes;
    its outgoing list contains exactly the legal nonempty advancement masks. -/
structure FiniteProblem (S : Type*) where
  terminal : S → Bool
  moves : S → List (ℕ × S)

def bellman {S : Type*} (P : FiniteProblem S) (cap : ℕ) : ℕ → S → ℕ
  | 0, s => if P.terminal s then 0 else cap
  | fuel + 1, s =>
      if P.terminal s then 0 else
      best cap ((P.moves s).map fun e => e.1 + bellman P cap fuel e.2)

/-- Literal finite paths in the supplied graph, with exact cost and move count. -/
inductive Path {S : Type*} (P : FiniteProblem S) : S → ℕ → ℕ → Prop
  | stop {s : S} (h : P.terminal s = true) : Path P s 0 0
  | step {s t : S} {c k n : ℕ} (hn : P.terminal s = false)
      (hmove : (c, t) ∈ P.moves s) (tail : Path P t k n) :
      Path P s (c + k) (n + 1)

end NormalizedSP
