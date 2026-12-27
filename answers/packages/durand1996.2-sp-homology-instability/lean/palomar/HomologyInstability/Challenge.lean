import Mathlib

-- Independent semantic specification; only these theorem holes are intentional.

namespace HomologyInstability

open Finset
open scoped BigOperators

inductive Base where
  | c | g
  deriving DecidableEq, Repr, Fintype

abbrev Cell := Option Base

def wordLength (k n q : ℕ) : ℕ := n + q * (k - 1)

/-- Row `i` is the binary two-run word `C^(n+q*i) G^(q*(k-1-i))`. -/
def word (k n q : ℕ) (i : Fin k) (p : Fin (wordLength k n q)) : Base :=
  if p.val < n + q * i.val then .c else .g

structure Alignment (k n q : ℕ) where
  width : ℕ
  place : Fin k → Fin (wordLength k n q) → Fin width
  strict : ∀ i, StrictMono (place i)
  cell : Fin k → Fin width → Cell
  on_residue : ∀ i p, cell i (place i p) = some (word k n q i p)
  no_extra : ∀ i c, cell i c ≠ none → ∃ p, place i p = c
  no_empty : ∀ c, ∃ i p, place i p = c

abbrev RowPair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

def present {ι : Type*} [Fintype ι] (x : ι → Cell) : ℕ :=
  (univ.filter fun c => x c ≠ none).card

def countC {ι : Type*} [Fintype ι] (x : ι → Cell) : ℕ :=
  (univ.filter fun c => x c = some .c).card

def leftGap {ι : Type*} [Fintype ι] (x y : ι → Cell) : ℕ :=
  (univ.filter fun c => x c ≠ none ∧ y c = none).card

def mismatch {ι : Type*} [Fintype ι] (x y : ι → Cell) : ℕ :=
  (univ.filter fun c => x c ≠ none ∧ y c ≠ none ∧ x c ≠ y c).card

/-- Ordinary unit-cost SP projection: equal symbols and gap-gap cost zero;
    unequal letters and either letter-gap orientation cost one. -/
def pairCost {ι : Type*} [Fintype ι] (x y : ι → Cell) : ℕ :=
  (univ.filter fun c => x c ≠ y c).card

def spCost {k n q : ℕ} (A : Alignment k n q) : ℕ :=
  ∑ p : RowPair k, pairCost (A.cell p.val.1) (A.cell p.val.2)

def spread (k : ℕ) : ℕ :=
  ∑ p : RowPair k, (p.val.2.val - p.val.1.val)

def optimumCost (k q : ℕ) : ℕ := q * spread k

def Homologous {k n q : ℕ} (A : Alignment k n q)
    (i j : Fin k) (p r : Fin (wordLength k n q)) : Prop :=
  A.place i p = A.place j r

instance {k n q : ℕ} (A : Alignment k n q)
    (i j : Fin k) (p r : Fin (wordLength k n q)) :
    Decidable (Homologous A i j p r) :=
  inferInstanceAs (Decidable (A.place i p = A.place j r))

/-- All rows put their `p`-th residue in the same column. -/
def Diagonal {k n q : ℕ} (A : Alignment k n q) : Prop :=
  ∀ i j p, A.place i p = A.place j p

/-- Number of labelled residue pairs in the ungapped reference. -/
def referencePairs (k n q : ℕ) : ℕ :=
  wordLength k n q * Fintype.card (RowPair k)

/-- Reference homologies retained by the alignment. The reference pairs the
    same residue index in every pair of rows; residue identities are not erased. -/
def retainedPairs {k n q : ℕ} (A : Alignment k n q) : ℕ :=
  ∑ p : RowPair k,
    (univ.filter fun r : Fin (wordLength k n q) =>
      Homologous A p.val.1 p.val.2 r r).card

def lostPairs {k n q : ℕ} (A : Alignment k n q) : ℕ :=
  referencePairs k n q - retainedPairs A

/-- The explicit matrix with whole-row offset `k-1-i`. -/
def shiftedCell (k n q : ℕ) (i : Fin k)
    (c : Fin (wordLength k n q + (k - 1))) : Cell :=
  if k - 1 - i.val ≤ c.val ∧ c.val < wordLength k n q + (k - 1 - i.val) then
    if c.val < n + q * i.val + (k - 1 - i.val) then some .c else some .g
  else none

def shiftedPosition (k n q : ℕ) (i : Fin k)
    (p : Fin (wordLength k n q)) : ℕ :=
  p.val + (k - 1 - i.val)

def diagonalAlignment {k : ℕ} (hk : 0 < k) (n q : ℕ) : Alignment k n q where
  width := wordLength k n q
  place := fun _ p => p
  strict := fun _ => strictMono_id
  cell := fun i p => some (word k n q i p)
  on_residue := fun _ _ => rfl
  no_extra := fun _ c _ => ⟨c, rfl⟩
  no_empty := fun c => ⟨⟨0, hk⟩, c, rfl⟩

/-- A concrete valid matrix with distinct whole-row offsets `k-1,k-2,...,0`. -/
def shiftedAlignment {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) : Alignment k n q where
  width := wordLength k n q + (k - 1)
  place := fun i p => ⟨shiftedPosition k n q i p, by
    have hp := p.isLt
    unfold shiftedPosition
    omega⟩
  strict := by
    intro i p r hpr
    change shiftedPosition k n q i p < shiftedPosition k n q i r
    unfold shiftedPosition
    have h : p.val < r.val := hpr
    omega
  cell := shiftedCell k n q
  on_residue := by
    intro i p
    have hp := p.isLt
    change shiftedCell k n q i
      ⟨shiftedPosition k n q i p, _⟩ = some (word k n q i p)
    unfold shiftedCell shiftedPosition word
    split_ifs <;> simp_all <;> omega
  no_extra := by
    intro i c hc
    have ho : k - 1 - i.val ≤ c.val ∧
        c.val < wordLength k n q + (k - 1 - i.val) := by
      by_contra ho
      exact hc (by simp only [shiftedCell, if_neg ho])
    let p : Fin (wordLength k n q) := ⟨c.val - (k - 1 - i.val), by omega⟩
    refine ⟨p, Fin.ext ?_⟩
    change shiftedPosition k n q i p = c.val
    dsimp [shiftedPosition, p]
    omega
  no_empty := by
    intro c
    let zero : Fin k := ⟨0, hk⟩
    let last : Fin k := ⟨k - 1, by omega⟩
    by_cases hc : c.val < wordLength k n q
    · let p : Fin (wordLength k n q) := ⟨c.val, hc⟩
      refine ⟨last, p, Fin.ext ?_⟩
      simp [shiftedPosition, p, last]
    · have hN : k - 1 ≤ wordLength k n q := by
        unfold wordLength
        omega
      let p : Fin (wordLength k n q) := ⟨c.val - (k - 1), by
        have hb := c.isLt
        omega⟩
      refine ⟨zero, p, Fin.ext ?_⟩
      dsimp [shiftedPosition, p, zero]
      omega

end HomologyInstability

namespace HomologyInstabilityChallenge

open HomologyInstability
open Finset
open scoped BigOperators

theorem count_difference_bound {ι : Type*} [Fintype ι] (x y : ι → Cell)
    (hlen : present x = present y) {d : ℕ}
    (hd : countC y = countC x + d) :
    d + leftGap x y ≤ pairCost x y := by
  sorry

theorem alignment_pair_lower_bound {k n q : ℕ} (A : Alignment k n q)
    (i j : Fin k) (hij : i ≤ j) :
    q * (j.val - i.val) + leftGap (A.cell i) (A.cell j) ≤
      pairCost (A.cell i) (A.cell j) := by
  sorry

theorem sp_lower_bound {k n q : ℕ} (A : Alignment k n q) :
    optimumCost k q ≤ spCost A := by
  sorry

theorem optimum_no_gaps {k n q : ℕ} (A : Alignment k n q)
    (hopt : spCost A = optimumCost k q) :
    ∀ i c, A.cell i c ≠ none := by
  sorry

theorem optimum_diagonal {k n q : ℕ} (hk : 0 < k) (A : Alignment k n q)
    (hopt : spCost A = optimumCost k q) : Diagonal A := by
  sorry

theorem optimum_homology {k n q : ℕ} (hk : 0 < k) (A : Alignment k n q)
    (hopt : spCost A = optimumCost k q) (i j : Fin k)
    (p r : Fin (wordLength k n q)) :
    Homologous A i j p r ↔ p = r := by
  sorry

theorem distinct_input_rows {k n q : ℕ} (hq : 0 < q) (i j : Fin k)
    (hij : i ≠ j) : word k n q i ≠ word k n q j := by
  sorry

theorem diagonal_cost {k : ℕ} (hk : 0 < k) (n q : ℕ) :
    spCost (diagonalAlignment hk n q) = optimumCost k q := by
  sorry

theorem shifted_pair_cost {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n)
    (hq : 0 < q) (i j : Fin k) (hij : i ≤ j) :
    pairCost ((shiftedAlignment (q := q) hk hn).cell i)
      ((shiftedAlignment (q := q) hk hn).cell j) = (q + 1) * (j.val - i.val) := by
  sorry

theorem shifted_cost {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) (hq : 0 < q) :
    spCost (shiftedAlignment (q := q) hk hn) = (q + 1) * spread k := by
  sorry

theorem shifted_retained_iff {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n)
    (i j : Fin k) (hij : i ≠ j) (p : Fin (wordLength k n q)) :
    Homologous (shiftedAlignment hk hn) i j p p ↔ False := by
  sorry

theorem shifted_retained {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) :
    retainedPairs (shiftedAlignment (q := q) hk hn) = 0 := by
  sorry

theorem shifted_lost {k n q : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) :
    lostPairs (shiftedAlignment (q := q) hk hn) = referencePairs k n q := by
  sorry

theorem optimum_positive {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    0 < optimumCost k q := by
  sorry

theorem reference_positive {k n q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    0 < referencePairs k n q := by
  sorry

theorem arbitrary_precision_obstruction (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ∃ A : Alignment k (k - 1) r,
      r * spCost A = (r + 1) * optimumCost k r ∧
      lostPairs A = referencePairs k (k - 1) r ∧
      0 < optimumCost k r ∧ 0 < referencePairs k (k - 1) r ∧
      (∀ B : Alignment k (k - 1) r, optimumCost k r ≤ spCost B) ∧
      (∀ B : Alignment k (k - 1) r, spCost B = optimumCost k r → Diagonal B) ∧
      (∀ i j : Fin k, i ≠ j → word k (k - 1) r i ≠ word k (k - 1) r j) := by
  sorry

end HomologyInstabilityChallenge
