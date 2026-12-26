import Mathlib

namespace TriplePacking

abbrev Column (k : ℕ) := Fin k → Option ℕ
abbrev Alignment (k : ℕ) := List (Column k)
abbrev PairCost := Option ℕ → Option ℕ → ℤ
abbrev RowPair (k : ℕ) := Fin k × Fin k
abbrev Triple (k : ℕ) := Finset (Fin k)
abbrev Packing (k : ℕ) := Finset (Triple k)

def present {k : ℕ} (a : Alignment k) (i : Fin k) : List ℕ :=
  a.filterMap fun c => c i

def valid {k : ℕ} (words : Fin k → List ℕ) (a : Alignment k) : Prop :=
  (∀ i, present a i = words i) ∧ (∀ c ∈ a, ∃ i, c i ≠ none)

def pairColumn (x y : Option ℕ) : Column 2 :=
  fun row => if row = 0 then x else y

def project {k : ℕ} (a : Alignment k) (ij : RowPair k) : Alignment 2 :=
  a.filterMap fun c =>
    if c ij.1 = none ∧ c ij.2 = none then none
    else some (pairColumn (c ij.1) (c ij.2))

def pairScore (cost : PairCost) (a : Alignment 2) : ℤ :=
  (a.map fun c => cost (c 0) (c 1)).sum

/-- Index of the zero-based residue, with a default for out-of-range inputs. -/
def columnTime : ℕ → List (Option ℕ) → ℕ
  | _, [] => 0
  | 0, some _ :: _ => 0
  | r + 1, some _ :: tail => 1 + columnTime r tail
  | r, none :: tail => 1 + columnTime r tail

def timeOf {k : ℕ} (a : Alignment k) (i : Fin k) (position : ℕ) : ℕ :=
  columnTime position (a.map fun c => c i)

def timeRelation {k : ℕ} (a : Alignment k) (ij : RowPair k)
    (r s : ℕ) : Ordering :=
  compare (timeOf a ij.1 r) (timeOf a ij.2 s)

def indexedPairs (k : ℕ) : Finset (RowPair k) :=
  Finset.univ.filter fun p => p.1 < p.2

def trianglePairs {k : ℕ} (t : Triple k) : Finset (RowPair k) :=
  (indexedPairs k).filter fun p => p.1 ∈ t ∧ p.2 ∈ t

def pairCosts {k : ℕ} (cost : PairCost) (a : Alignment k)
    (p : RowPair k) : ℤ := pairScore cost (project a p)

def score {k : ℕ} (cost : PairCost) (a : Alignment k) : ℤ :=
  ∑ p ∈ indexedPairs k, pairCosts cost a p

def IsPacking {k : ℕ} (P : Packing k) : Prop :=
  (∀ t ∈ P, t.card = 3) ∧
    ∀ p ∈ indexedPairs k, (P.filter fun t => p ∈ trianglePairs t).card ≤ 1

def gainSum {k : ℕ} (gain : Triple k → ℤ) (P : Packing k) : ℤ :=
  ∑ t ∈ P, gain t

def adjusted {k : ℕ} (lower upper : Triple k → ℤ) (P : Packing k)
    (t : Triple k) : ℤ :=
  if t ∈ P then lower t else upper t

def boxDifference {k : ℕ} (lower upper : Triple k → ℤ) (P Q : Packing k) : ℤ :=
  gainSum upper (Q \ P) - gainSum lower (P \ Q)

def weakPatterns : Finset (Fin 3 → Fin 3) := Finset.univ

def pattern (rank : Fin 3 → Fin 3) (p : RowPair 3) : Ordering :=
  compare (rank p.1) (rank p.2)

end TriplePacking
