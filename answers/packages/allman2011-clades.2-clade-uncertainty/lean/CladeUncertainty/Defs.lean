import Mathlib

/-! Definitions shared verbatim by the independent Palomar challenge.
These are finite sets, exact counts and finite measures, not a stochastic MSC
implementation. The proof files state the required exchangeability explicitly. -/

namespace CladeUncertainty

open Finset

def Laminar {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∀ D ∈ H, ∀ E ∈ H, D ⊆ E ∨ E ⊆ D ∨ Disjoint D E

def hits {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (keep : Finset α → Bool) (a b : α) : Finset (Finset α) :=
  H.filter fun D => keep D = true ∧ a ∈ D ∧ b ∉ D

def contrast {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (keep : Finset α → Bool) (a b : α) : ℤ :=
  (hits H keep a b).card - (hits H keep b a).card

def outsideSelector {α : Type*} [DecidableEq α] (A C : Finset α)
    (D : Finset α) : Bool := decide (D \ A = C)

def cladeScore {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (A C : Finset α) (a b : α) : ℤ :=
  contrast H (outsideSelector A C) a b

/-- The original subset-indexed Theorem 6 expression, evaluated at one
gene tree's clade indicators rather than at population probabilities. -/
def invariantScore {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (A C : Finset α) (a b : α) : ℤ :=
  ∑ S ∈ (A \ {a, b}).powerset,
    ((if insert a S ∪ C ∈ H then (1 : ℤ) else 0) -
      (if insert b S ∪ C ∈ H then (1 : ℤ) else 0))

def swapSet {α : Type*} [DecidableEq α] (a b : α) (D : Finset α) : Finset α :=
  D.image (Equiv.swap a b)

def swapFamily {α : Type*} [DecidableEq α] (a b : α)
    (H : Finset (Finset α)) : Finset (Finset α) := H.image (swapSet a b)

def expand {ι α : Type*} [DecidableEq α] (blocks : ι → Finset α)
    (D : Finset ι) : Finset α := D.biUnion blocks

def expandedSelector {ι α : Type*} [DecidableEq α]
    (blocks : ι → Finset α) (A C : Finset α) (D : Finset ι) : Bool :=
  outsideSelector A C (expand blocks D)

def DisjointBlocks {ι α : Type*} [DecidableEq α] (blocks : ι → Finset α) : Prop :=
  ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)

def mass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (z : Ω → ℤ) (r : ℤ) : ℝ :=
  ∑ ω, if z ω = r then p ω else 0

def firstMoment {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (z : Ω → ℤ) : ℝ :=
  ∑ ω, p ω * (z ω : ℝ)

def signed (a : ℤ) (s : Bool) : ℤ := if s then a else -a

def signMass {ι : Type*} [Fintype ι] (p : ι → ℤ → ℝ)
    (a : ι → ℤ) (s : ι → Bool) : ℝ := ∏ i, p i (signed (a i) (s i))

def tailRank {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (t : Ω → ℕ) (ω : Ω) : ℕ := (univ.filter fun ν => t ω ≤ t ν).card

def rejected {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (t : Ω → ℕ) (k : ℕ) : Finset Ω := univ.filter fun ω => tailRank t ω ≤ k

/-- One occurrence per labelled sign vector; duplicate totals are retained. -/
def signedSums : List ℤ → List ℤ
  | [] => [0]
  | a :: as => (signedSums as).map (fun s => a + s) ++
      (signedSums as).map (fun s => -a + s)

def occurrences (s : ℤ) : List ℤ → ℕ
  | [] => 0
  | x :: xs => (if x = s then 1 else 0) + occurrences s xs

/-- The recurrence used by the exact signed-sum dynamic program. -/
def ways : List ℤ → ℤ → ℕ
  | [], s => if s = 0 then 1 else 0
  | a :: as, s => ways as (s - a) + ways as (s + a)

def squareSum (xs : List ℤ) : ℤ := (xs.map fun x => x ^ 2).sum

def absoluteBudget (xs : List ℤ) : ℤ := (xs.map abs).sum

/-- The complete proper nontrivial clades of the rooted caterpillar
`(((a,b),c),d)`. Singleton clades and the full four-set are immaterial. -/
def caterpillar4 (a b c : Fin 4) : Finset (Finset (Fin 4)) := {{a, b}, {a, b, c}}

def IsCaterpillar4 (H : Finset (Finset (Fin 4))) : Prop :=
  ∃ a b c d : Fin 4, ({a, b, c, d} : Finset (Fin 4)) = univ ∧
    H = caterpillar4 a b c

def leftBase : Fin 3 → Finset (Finset (Fin 4))
  | 0 => caterpillar4 0 3 1
  | 1 => caterpillar4 0 1 2
  | 2 => caterpillar4 0 2 3

def rightBase : Fin 3 → Finset (Finset (Fin 4))
  | 0 => caterpillar4 0 1 3
  | 1 => caterpillar4 0 2 1
  | 2 => caterpillar4 0 3 2

def leftSample (i : Fin 3) (s : Bool) : Finset (Finset (Fin 4)) :=
  if s then swapFamily 0 2 (leftBase i) else leftBase i

def rightSample (i : Fin 3) (s : Bool) : Finset (Finset (Fin 4)) :=
  if s then swapFamily 0 2 (rightBase i) else rightBase i

def exampleScore (H : Finset (Finset (Fin 4))) : ℤ :=
  cladeScore H {0, 1, 2} {3} 0 2

def cladeCount (sample : Fin 3 → Bool → Finset (Finset (Fin 4)))
    (D : Finset (Fin 4)) : ℕ := ∑ i, ∑ s : Bool, if D ∈ sample i s then 1 else 0

end CladeUncertainty
