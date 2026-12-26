import Mathlib

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace LocalBioNJ

abbrev Matrix (n : ℕ) := Fin n → Fin n → ℝ

def q {n : ℕ} (D : Matrix n) (R : Finset (Fin n)) (a b : Fin n) : ℝ :=
  ((R.card : ℝ) - 2) * D a b - (∑ c ∈ R, D a c) - (∑ c ∈ R, D b c)

def cutDistance {n : ℕ} (S : Finset (Fin n)) (w : ℝ) (a b : Fin n) : ℝ :=
  if (a ∈ S ↔ b ∈ S) then 0 else w

def oppositeReward {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : ℝ :=
  if a ∈ S then
    if b ∈ S then ((Finset.univ \ S).card : ℝ) else 1
  else if b ∈ S then 1 else (S.card : ℝ)

/-- One orientation per internal split, with separate pendant lengths. -/
structure WeightedSplits (n : ℕ) where
  splits : Finset (Finset (Fin n))
  length : Finset (Fin n) → ℝ
  pendant : Fin n → ℝ

def WeightedSplits.distance {n : ℕ} (T : WeightedSplits n) : Matrix n :=
  fun a b => if a = b then 0 else T.pendant a + T.pendant b +
    ∑ S ∈ T.splits, cutDistance S (T.length S) a b

def Compatible {n : ℕ} (S T : Finset (Fin n)) : Prop :=
  Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S ∪ T = Finset.univ

def PositiveBinary {n : ℕ} (T : WeightedSplits n) : Prop :=
  T.splits.card = n - 3 ∧ (∀ a, 0 < T.pendant a) ∧
  (∀ S ∈ T.splits, 2 ≤ S.card ∧ 2 ≤ (Finset.univ \ S).card ∧ 0 < T.length S) ∧
  (∀ S ∈ T.splits, ∀ U ∈ T.splits, Compatible S U ∧ U ≠ Finset.univ \ S)

def CherryIn {n : ℕ} (T : WeightedSplits n) (R : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∀ S ∈ T.splits, 2 ≤ (R ∩ S).card → 2 ≤ (R \ S).card → (a ∈ S ↔ b ∈ S)

def CommonOrder {n : ℕ} (rank : Fin n → Fin n → ℕ) : Prop :=
  (∀ a b, rank a b = rank b a) ∧
  (∀ a b c d, a ≠ b → c ≠ d → rank a b = rank c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c))

def Lower {n : ℕ} (Q : Matrix n) (rank : Fin n → Fin n → ℕ)
    (a b c d : Fin n) : Prop :=
  Q a b < Q c d ∨ (Q a b = Q c d ∧ rank a b < rank c d)

def RowNext {n : ℕ} (Q : Matrix n) (rank : Fin n → Fin n → ℕ)
    (edges : Fin n → Fin n → Prop) (next : Fin n → Fin n) : Prop :=
  ∀ a, (∃ b, b ≠ a ∧ edges a b) →
    next a ≠ a ∧ edges a (next a) ∧
      ∀ b, b ≠ a → b ≠ next a → edges a b → Lower Q rank a (next a) a b

def ReachesPair {n : ℕ} (next : Fin n → Fin n) (a i j : Fin n) : Prop :=
  next i = j ∧ next j = i ∧ ∃ k : ℕ, (next^[k]) a = i ∨ (next^[k]) a = j

noncomputable def BadStarts {n : ℕ} (T : WeightedSplits n) (next : Fin n → Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun a => ∃ i j, i ≠ j ∧
    ReachesPair next a i j ∧ ¬ CherryIn T Finset.univ i j

abbrev PairSplit {n : ℕ} (S : Finset (Fin n)) (a b c d : Fin n) : Prop :=
  (a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S) ∨ (a ∉ S ∧ b ∉ S ∧ c ∈ S ∧ d ∈ S)

/-- Every quartet of distinct leaves is resolved by an internal split. -/
def ResolvedQuartets {n : ℕ} (T : WeightedSplits n) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ S ∈ T.splits, PairSplit S a b c d ∨ PairSplit S a c b d ∨ PairSplit S a d b c

def QuartetMargin {n : ℕ} (D : Matrix n) (i j k l : Fin n) : ℝ :=
  min (D i k + D j l) (D i l + D j k) - (D i j + D k l)

def Guarded {n : ℕ} (D : Matrix n) (R : Finset (Fin n)) (h : ℝ) (i j : Fin n) : Prop :=
  ∀ k ∈ R, ∀ l ∈ R, k ≠ l → k ≠ i → k ≠ j → l ≠ i → l ≠ j →
    h < QuartetMargin D i j k l

def DistanceError {n : ℕ} (D E : Matrix n) (delta : ℝ) : Prop :=
  ∀ a b, |D a b - E a b| ≤ delta

def limb {n : ℕ} (D : Matrix n) (R : Finset (Fin n)) (i j : Fin n) : ℝ :=
  (D i j + ((∑ k ∈ R, D i k) - (∑ k ∈ R, D j k)) / ((R.card : ℝ) - 2)) / 2

def distanceReduction {n : ℕ} (D : Matrix n) (R : Finset (Fin n)) (i j k : Fin n)
    (lambda : ℝ) : ℝ :=
  lambda * (D i k - limb D R i j) + (1 - lambda) * (D j k - (D i j - limb D R i j))

def varianceReduction {n : ℕ} (V : Matrix n) (i j k : Fin n) (lambda : ℝ) : ℝ :=
  lambda * V i k + (1 - lambda) * V j k - lambda * (1 - lambda) * V i j

def bioWeight {n : ℕ} (V : Matrix n) (R : Finset (Fin n)) (i j : Fin n) : ℝ :=
  let numerator := ∑ k ∈ (R.erase i).erase j, (V j k - V i k)
  let denominator := 2 * ((R.card : ℝ) - 2) * V i j
  if 0 < denominator then min 1 (max 0 (1 / 2 + numerator / denominator))
  else if denominator = 0 ∧ numerator = 0 then 1 / 2
  else if 0 < numerator then 1 else 0

/-- A six-leaf caterpillar with internal lengths three, one, and three. -/
def sixTree : WeightedSplits 6 :=
  ⟨{{0, 1}, {0, 1, 2}, {4, 5}}, fun S => if 2 ∈ S then 1 else 3, fun _ => 1⟩

def sixRow : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

end LocalBioNJ
