module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace DinucleotideChanges

open scoped BigOperators

/-- The four coordinates are A, C, G, T in that order. -/
abbrev Base := Fin 4
abbrev Dinuc := Base × Base

def rc (x : Dinuc) : Dinuc := (x.2.rev, x.1.rev)

def hamming (x y : Dinuc) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2 = y.2 then 0 else 1)

def bin (x : Dinuc) : ℕ := 4 * x.1.val + x.2.val

def pairCode (p : Dinuc × Dinuc) : ℕ := 16 * bin p.1 + bin p.2

def orderedPairs (distance : ℕ) : Finset (Dinuc × Dinuc) :=
  Finset.univ.filter (fun p => hamming p.1 p.2 = distance)

def unorderedPairs (distance : ℕ) : Finset (Dinuc × Dinuc) :=
  (orderedPairs distance).filter (fun p => bin p.1 < bin p.2)

def rcPair (p : Dinuc × Dinuc) : Dinuc × Dinuc := (rc p.1, rc p.2)

def sortedPair (p : Dinuc × Dinuc) : Dinuc × Dinuc :=
  if bin p.1 ≤ bin p.2 then p else (p.2, p.1)

def strandDirectedPairs (distance : ℕ) : Finset (Dinuc × Dinuc) :=
  (orderedPairs distance).filter (fun p => pairCode p ≤ pairCode (rcPair p))

def strandUnorderedPairs (distance : ℕ) : Finset (Dinuc × Dinuc) :=
  (unorderedPairs distance).filter (fun p => pairCode p ≤ pairCode (sortedPair (rcPair p)))

def withDiagonal {S : Type} [Fintype S] [DecidableEq S] {R : Type*} [Ring R]
    (rate : S → S → R) : Matrix S S R :=
  fun i j => if i = j then -(∑ k, if k = i then 0 else rate i k) else rate i j

def IsGenerator {S : Type} [Fintype S] (A : Matrix S S ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ A i j) ∧ (∀ i, (∑ j, A i j) = 0)

def reversibleGenerator (a : Dinuc → Dinuc → ℝ) (pi : Dinuc → ℝ) : Matrix Dinuc Dinuc ℝ :=
  withDiagonal (fun i j => a i j * pi j)

def strandInvariant (Q : Matrix Dinuc Dinuc ℝ) : Prop :=
  ∀ i j, Q (rc i) (rc j) = Q i j

def rawPair {S : Type} [Fintype S] [DecidableEq S]
    (outgroup diags tip : Matrix S S ℝ) : Matrix S S ℝ :=
  outgroup.transpose * diags * tip

/-- The matrix exponential on the finite state space. -/
noncomputable def expMat {S : Type} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) : Matrix S S ℝ :=
  NormedSpace.exp A

def aa : Dinuc := (0, 0)
def ac : Dinuc := (0, 1)
def tt : Dinuc := (3, 3)
def gt : Dinuc := (2, 3)

def orbit (x : Dinuc) : Prop := x = aa ∨ x = ac ∨ x = tt ∨ x = gt

def nextCycle (x : Dinuc) : Dinuc :=
  if x = aa then ac else if x = ac then tt else if x = tt then gt else if x = gt then aa else x

def previousCycle (x : Dinuc) : Dinuc :=
  if x = aa then gt else if x = gt then tt else if x = tt then ac else if x = ac then aa else x

def cycleMatrix {R : Type*} [Zero R] [One R] (next : Dinuc → Dinuc) : Matrix Dinuc Dinuc R :=
  fun i j => if next i = j then 1 else 0

instance (i : Dinuc) : Decidable (orbit i) :=
  inferInstanceAs (Decidable (i = aa ∨ i = ac ∨ i = tt ∨ i = gt))

def backgroundRates {R : Type*} [Ring R] : Matrix Dinuc Dinuc R :=
  withDiagonal (fun i j => if (orbit i ∧ ¬ orbit j) ∨ (¬ orbit i ∧ orbit j) then 1 else 0)

abbrev background : Matrix Dinuc Dinuc ℝ := backgroundRates

noncomputable def cyclicGenerator (t₀ : ℝ) (next : Dinuc → Dinuc) : Matrix Dinuc Dinuc ℝ :=
  background + (Real.pi / t₀) • (cycleMatrix next - 1)

end DinucleotideChanges
