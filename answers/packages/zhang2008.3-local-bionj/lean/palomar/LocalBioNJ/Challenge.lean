import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace LocalBioNJChallenge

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
  let numerator := ∑ k ∈ (R.erase i).erase j, V j k - V i k
  let denominator := 2 * ((R.card : ℝ) - 2) * V i j
  if 0 < denominator then min 1 (max 0 (1 / 2 + numerator / denominator))
  else if denominator = 0 ∧ numerator = 0 then 1 / 2
  else if 0 < numerator then 1 else 0


theorem split_score {n : ℕ} (S : Finset (Fin n)) (w : ℝ) (a b : Fin n) (hab : a ≠ b) :
    -(q (cutDistance S w) Finset.univ a b) / 2 = w * oppositeReward S a b :=
  sorry

theorem reciprocal_basin {n : ℕ} (Q : Matrix n) (rank : Fin n → Fin n → ℕ)
    (edges : Fin n → Fin n → Prop) (next : Fin n → Fin n)
    (symmetric : ∀ a b, Q a b = Q b a ∧ (edges a b ↔ edges b a))
    (order : CommonOrder rank) (rule : RowNext Q rank edges next)
    (a : Fin n) (eligible : ∃ b, b ≠ a ∧ edges a b) :
    ∃ i j, i ≠ j ∧ ReachesPair next a i j :=
  sorry

theorem true_cherry_row {n : ℕ} (hn : 4 ≤ n) (T : WeightedSplits n)
    (tree : PositiveBinary T) (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (real : CherryIn T Finset.univ a b) :
    q T.distance Finset.univ a b < q T.distance Finset.univ a c :=
  sorry

theorem sharp_upper_bound {n : ℕ} (hn : 4 ≤ n) (T : WeightedSplits n)
    (tree : PositiveBinary T) (rank : Fin n → Fin n → ℕ) (order : CommonOrder rank)
    (next : Fin n → Fin n)
    (rule : RowNext (q T.distance Finset.univ) rank (fun _ _ => True) next) :
    (BadStarts T next).card ≤ n - 4 ∧ (n ≤ 5 → (BadStarts T next).card = 0) :=
  sorry

theorem high_false_basin (n : ℕ) (hn : 6 ≤ n) :
    ∃ (T : WeightedSplits n) (rank : Fin n → Fin n → ℕ) (next : Fin n → Fin n)
      (i j : Fin n), PositiveBinary T ∧ CommonOrder rank ∧
      RowNext (q T.distance Finset.univ) rank (fun _ _ => True) next ∧
      i ≠ j ∧ ¬ CherryIn T Finset.univ i j ∧
      (BadStarts T next).card = n - 4 ∧
      ∃ B : Finset (Fin n), B.card = n - 4 ∧ ∀ a ∈ B, ReachesPair next a i j :=
  sorry

theorem quartet_guard_exact {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (D : Matrix n) (delta : ℝ) (noisy : DistanceError D T.distance delta)
    (large : ∀ S ∈ T.splits, 2 * delta < T.length S)
    (R : Finset (Fin n)) (many : 4 ≤ R.card) (a b : Fin n)
    (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b) :
    Guarded D R 0 a b ↔ CherryIn T R a b :=
  sorry

theorem quartet_guard_certificate {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (D : Matrix n) (delta : ℝ) (noisy : DistanceError D T.distance delta)
    (R : Finset (Fin n)) (many : 4 ≤ R.card) (a b : Fin n)
    (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b)
    (cert : Guarded D R (4 * delta) a b) : CherryIn T R a b :=
  sorry

theorem bioWeight_minimizes {n : ℕ} (V : Matrix n) (R : Finset (Fin n))
    (many : 3 ≤ R.card) (i j : Fin n) (iR : i ∈ R) (jR : j ∈ R) (ij : i ≠ j)
    (lambda : ℝ) (valid : 0 ≤ lambda ∧ lambda ≤ 1) :
    (∑ k ∈ (R.erase i).erase j, varianceReduction V i j k (bioWeight V R i j)) ≤
      ∑ k ∈ (R.erase i).erase j, varianceReduction V i j k lambda :=
  sorry

end LocalBioNJChallenge
