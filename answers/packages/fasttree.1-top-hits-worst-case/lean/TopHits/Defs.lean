module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace TopHits

open scoped BigOperators

abbrev Alignment (n width : ℕ) := Fin n → Fin width → Bool
abbrev Distance (n : ℕ) := Fin n → Fin n → ℝ
abbrev Ranking (n : ℕ) := Fin n → List (Fin n)

noncomputable def mismatch {n width : ℕ} (X : Alignment n width) (i j : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun site => X i site ≠ X j site).card

noncomputable def raw {n width : ℕ} (X : Alignment n width) : Distance n :=
  fun i j => (mismatch X i j : ℝ) / width

noncomputable def out {n : ℕ} (d : Distance n) (i : Fin n) : ℝ :=
  ∑ j, d i j

noncomputable def criterion {n : ℕ} (d : Distance n) (i j : Fin n) : ℝ :=
  ((n : ℝ) - 2) * d i j - out d i - out d j

def Complete {n : ℕ} (order : List (Fin n)) : Prop :=
  order.Perm (List.finRange n)

def Ranked {n : ℕ} (d : Distance n) (ranking : Ranking n) : Prop :=
  ∀ i, Complete (ranking i) ∧
    (ranking i).Pairwise (fun x y => criterion d i x ≤ criterion d i y)

def SeedOrder {n : ℕ} (d : Distance n) (order : List (Fin n)) : Prop :=
  Complete order ∧ order.Pairwise (fun i j => out d i ≤ out d j)

def trueHits {n : ℕ} (ranking : Ranking n) (m : ℕ) (i : Fin n) : List (Fin n) :=
  ((ranking i).filter fun j => decide (i ≠ j)).take m

def transferPrefix {n : ℕ} (ranking : Ranking n) (m : ℕ) (seed : Fin n) : List (Fin n) :=
  (ranking seed).take (2 * m)

def transferred {n : ℕ} (ranking : Ranking n) (m : ℕ) (seed recipient : Fin n) :
    List (Fin n) :=
  ((ranking recipient).filter fun i =>
    decide (i ≠ recipient ∧ i ∈ transferPrefix ranking m seed)).take m

noncomputable def eligible {n : ℕ}
    (d : Distance n) (ranking : Ranking n) (m : ℕ) (alpha : ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact (trueHits ranking m i).toFinset.filter
    (fun j => d i j ≤ alpha * d i ((ranking i)[2 * m - 1]?.getD i))

def scanStep {n : ℕ} (neighbors : Fin n → Finset (Fin n))
    (state : Finset (Fin n) × List (Fin n)) (i : Fin n) :
    Finset (Fin n) × List (Fin n) :=
  if i ∈ state.1 then state else (state.1 ∪ insert i (neighbors i), state.2 ++ [i])

def scan {n : ℕ} (neighbors : Fin n → Finset (Fin n)) (order : List (Fin n)) :
    Finset (Fin n) × List (Fin n) :=
  order.foldl (scanStep neighbors) (∅, [])

def scanStepCounted {n : ℕ} (neighbors : Fin n → Finset (Fin n)) (m : ℕ)
    (acc : (Finset (Fin n) × List (Fin n)) × ℕ) (i : Fin n) :
    (Finset (Fin n) × List (Fin n)) × ℕ :=
  let state := acc.1
  let charge := if i ∈ state.1 then 0 else n + 2 * m * (neighbors i \ state.1).card
  (scanStep neighbors state i, acc.2 + charge)

def countedEvaluations {n : ℕ} (neighbors : Fin n → Finset (Fin n))
    (order : List (Fin n)) (m : ℕ) : ℕ :=
  (order.foldl (scanStepCounted neighbors m) ((∅, []), 0)).2

def leafEvaluations (n m scanned : ℕ) : ℕ :=
  n * scanned + 2 * m * (n - scanned)

abbrev BitWord (k : ℕ) := Fin k → ZMod 2

noncomputable def bitIndex (k : ℕ) : Fin (2 ^ k) ≃ BitWord k :=
  Fintype.equivOfCardEq (by simp)

def parityDot {k : ℕ} (a b : BitWord k) : ZMod 2 := ∑ j, a j * b j

noncomputable def Walsh (k : ℕ) : Alignment (2 ^ k) (2 ^ k) :=
  fun i j => decide (parityDot (bitIndex k i) (bitIndex k j) = 1)

def missTaxa (m : ℕ) : ℕ := m * m

def missOther (m : ℕ) : ℕ := missTaxa m - m - 2

def missWidth (m : ℕ) : ℕ :=
  2 * (missOther m - 1) + (m + 1) + (m + 2) + missOther m * (4 * missOther m)

def inC (m : ℕ) (i : Fin (missTaxa m)) : Prop :=
  2 ≤ i.val ∧ i.val < m + 2

noncomputable def missDistance (m : ℕ) (i j : Fin (missTaxa m)) : ℕ := by
  classical
  let q := missOther m
  let cut := fun (side : Fin (missTaxa m) → Prop) (weight : ℕ) =>
    if (side i ↔ side j) then 0 else weight
  let pendant := fun x : Fin (missTaxa m) => if m + 2 ≤ x.val then 4 * q else 1
  exact cut (fun x => 1 ≤ x.val ∧ x.val < m + 2) (q - 1) +
    cut (inC m) (q - 1) + cut (fun x => m + 2 ≤ x.val) (m + 1) +
    (if i = j then 0 else pendant i + pendant j)

def missSeed (m : ℕ) (hm : 4 ≤ m) : Fin (missTaxa m) := ⟨0, by unfold missTaxa; exact Nat.mul_pos (by omega) (by omega)⟩

def missRecipient (m : ℕ) (hm : 4 ≤ m) : Fin (missTaxa m) :=
  ⟨1, by
    have h : 2 ≤ m := by omega
    unfold missTaxa
    have hprod : 2 * 2 ≤ m * m := Nat.mul_le_mul h h
    omega⟩

end TopHits
-- END SHARED DEFINITIONS
