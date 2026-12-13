import Mathlib

namespace CoffeeReplication

open scoped BigOperators

abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Path (n : ℕ) := List (Mask n)
abbrev Lengths (n : ℕ) := Fin n → ℕ
abbrev Library (n : ℕ) := Fin n → Fin n → Finset (ℕ × ℕ)
abbrev Weights (n : ℕ) := Fin n → Fin n → ℚ
abbrev Coord (n : ℕ) := Fin n → ℕ

def advances {n : ℕ} (mask : Mask n) (i : Fin n) : ℕ :=
  if i ∈ mask then 1 else 0

def next {n : ℕ} (x : Coord n) (mask : Mask n) : Coord n :=
  fun i => x i + advances mask i

def zeroCoord {n : ℕ} : Coord n := fun _ => 0

def valid {n : ℕ} (length : Lengths n) (P : Path n) : Prop :=
  (∀ mask ∈ P, mask.Nonempty) ∧ P.foldl next zeroCoord = length

def sourceValid {n : ℕ} (len : Lengths n) (P : Path n) : Prop :=
  valid len P ∧ ∃ m ∈ P, 2 ≤ m.card

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

def both {n : ℕ} (i j : Fin n) (m : Mask n) : ℕ :=
  if i ∈ m ∧ j ∈ m then 1 else 0

def either {n : ℕ} (i j : Fin n) (m : Mask n) : ℕ :=
  if i ∈ m ∨ j ∈ m then 1 else 0

def hitAt {n : ℕ} (L : Library n) (i j : Fin n) (x : Coord n) (m : Mask n) : ℕ :=
  if i ∈ m ∧ j ∈ m ∧ (x i, x j) ∈ L i j then 1 else 0

def hitCountFrom {n : ℕ} (L : Library n) (i j : Fin n) (x : Coord n) : Path n → ℕ
  | [] => 0
  | m :: ms => hitAt L i j x m + hitCountFrom L i j (next x m) ms

def pairLength {n : ℕ} (i j : Fin n) (P : Path n) : ℕ :=
  (P.map (either i j)).sum

def coAdvances {n : ℕ} (i j : Fin n) (P : Path n) : ℕ :=
  (P.map (both i j)).sum

def numerator {n : ℕ} (w : Weights n) (L : Library n) (P : Path n) : ℚ :=
  ∑ p ∈ pairs n, w p.1 p.2 * (hitCountFrom L p.1 p.2 zeroCoord P : ℚ)

def denominator {n : ℕ} (w : Weights n) (P : Path n) : ℚ :=
  ∑ p ∈ pairs n, w p.1 p.2 * (pairLength p.1 p.2 P : ℚ)

def score {n : ℕ} (w : Weights n) (L : Library n) (P : Path n) : ℚ :=
  numerator w L P / denominator w P

def positiveBound {n : ℕ} (w : Weights n) (len : Lengths n) : ℚ :=
  ∑ p ∈ pairs n, w p.1 p.2 * (max (len p.1) (len p.2) : ℚ)

def maxDenominator {n : ℕ} (w : Weights n) (len : Lengths n) : ℚ :=
  ∑ p ∈ pairs n, w p.1 p.2 * ((len p.1 + len p.2 : ℕ) : ℚ)

def nonnegative {n : ℕ} (w : Weights n) : Prop :=
  ∀ p ∈ pairs n, 0 ≤ w p.1 p.2

def thresholdStep {n : ℕ} (w : Weights n) (L : Library n) (r : ℚ)
    (x : Coord n) (m : Mask n) : ℚ :=
  ∑ p ∈ pairs n, w p.1 p.2 *
    ((hitAt L p.1 p.2 x m : ℚ) - r * (either p.1 p.2 m : ℚ))

def thresholdPath {n : ℕ} (w : Weights n) (L : Library n) (r : ℚ) (x : Coord n) :
    Path n → ℚ
  | [] => 0
  | m :: ms => thresholdStep w L r x m + thresholdPath w L r (next x m) ms

def clone {n k : ℕ} (classOf : Fin n → Fin k) (P : Path k) : Path n :=
  P.map fun m => Finset.univ.filter (fun row => classOf row ∈ m)

def restrict {n k : ℕ} (r : Fin k → Fin n) (P : Path n) : Path k :=
  (P.map fun m => Finset.univ.filter (fun a => r a ∈ m)).filter (fun m => decide m.Nonempty)

def multiplicity {n k : ℕ} (classOf : Fin n → Fin k) (a : Fin k) : ℕ :=
  (Finset.univ.filter fun row => classOf row = a).card

def dividedWeight {n k : ℕ} (classOf : Fin n → Fin k) (w : Weights k) : Weights n :=
  fun i j =>
    let a := classOf i
    let b := classOf j
    if a = b then 0 else
      w (min a b) (max a b) / ((multiplicity classOf a * multiplicity classOf b : ℕ) : ℚ)

def copiedLibrary {n k : ℕ} (classOf : Fin n → Fin k) (L : Library k) : Library n :=
  fun i j =>
    let a := classOf i
    let b := classOf j
    if a = b then ∅ else if a < b then L a b else (L b a).image Prod.swap

def selects {n k : ℕ} (classOf : Fin n → Fin k) (r : Fin k → Fin n) : Prop :=
  ∀ a, classOf (r a) = a

noncomputable def representatives {n k : ℕ} (classOf : Fin n → Fin k) :
    Finset (Fin k → Fin n) := by
  classical
  exact Finset.univ.filter (selects classOf)

noncomputable def mean {α : Type} (R : Finset α) (f : α → ℚ) : ℚ :=
  (∑ r ∈ R, f r) / (R.card : ℚ)

noncomputable def perturbation {n : ℕ} (w : Weights n) (len : Lengths n)
    (L M : Library n) : ℚ :=
  min 1
    ((∑ p ∈ pairs n, w p.1 p.2 *
      (max ((L p.1 p.2 \ M p.1 p.2).card) ((M p.1 p.2 \ L p.1 p.2).card) : ℚ)) /
      positiveBound w len)

def diagonal : Finset (ℕ × ℕ) := (Finset.range 4).image fun r => (r, r)

def baseX : Path 3 := List.replicate 4 {0, 1} ++ List.replicate 4 {2}
def baseY : Path 3 := List.replicate 4 {0} ++ List.replicate 4 {1, 2}

def exampleClass (i : Fin 6) : Fin 3 :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else 2

def baseWeight (i j : Fin 3) : ℚ :=
  if i = 0 ∧ j = 1 then 3 else 1

def ordinaryExpanded (i j : Fin 6) : ℚ :=
  if 2 ≤ i.val ∧ 2 ≤ j.val then 4 else if i.val = 0 ∧ j.val = 1 then 3 else 1

end CoffeeReplication
