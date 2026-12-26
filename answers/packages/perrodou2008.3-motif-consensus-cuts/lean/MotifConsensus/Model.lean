import Mathlib

open scoped BigOperators

namespace MotifConsensus

structure Instance (n : ℕ) where
  size : Fin n → ℕ
  unary : Fin n → ℕ → ℝ
  pair : Fin n → Fin n → ℕ → ℕ → ℝ

abbrev Placement {n : ℕ} (m : Instance n) := (i : Fin n) → Fin (m.size i)

def delta (w : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  w a b + w (a+1) (b+1) - w (a+1) b - w a (b+1)

noncomputable def score {n : ℕ} (m : Instance n) (p : Placement m) : ℝ :=
  (∑ i, m.unary i (p i).val) +
  ∑ i, ∑ j, if i < j then m.pair i j (p i).val (p j).val else 0

noncomputable def negativeLoss {n : ℕ} (m : Instance n) (p : Placement m) : ℝ :=
  ∑ i, ∑ j, if i < j then
    ∑ a ∈ Finset.range (p i).val, ∑ b ∈ Finset.range (p j).val,
      max 0 (-delta (m.pair i j) a b)
    else 0

noncomputable def relaxedScore {n : ℕ} (m : Instance n) (p : Placement m) : ℝ :=
  score m p + negativeLoss m p

def badPair {n : ℕ} (m : Instance n) (i j : Fin n) : Prop :=
  i < j ∧ ∃ a b, a+1 < m.size i ∧ b+1 < m.size j ∧ delta (m.pair i j) a b < 0

def Cover {n : ℕ} (m : Instance n) (c : Finset (Fin n)) : Prop :=
  ∀ i j, badPair m i j → i ∈ c ∨ j ∈ c

def matchingChoices {n : ℕ} {m : Instance n} (c : Finset (Fin n))
    (p h : Placement m) : Prop := ∀ i ∈ c, p i = h i

noncomputable def conditionalRelaxation {n : ℕ} (m : Instance n)
    (c : Finset (Fin n)) (p : Placement m) : ℝ :=
  score m p + ∑ i, ∑ j, if i < j ∧ i ∉ c ∧ j ∉ c then
    ∑ a ∈ Finset.range (p i).val, ∑ b ∈ Finset.range (p j).val,
      max 0 (-delta (m.pair i j) a b)
    else 0

def flipIndex (d : ℕ) (rev : Bool) (a : ℕ) : ℕ :=
  if rev then d - 1 - a else a

def oriented (d e : ℕ) (u v : Bool) (w : ℕ → ℕ → ℝ) :
    ℕ → ℕ → ℝ := fun a b => w (flipIndex d u a) (flipIndex e v b)

abbrev CutVertex {n : ℕ} (m : Instance n) :=
  Bool ⊕ ((i : Fin n) × Fin (m.size i - 1))

def prefixSide {n : ℕ} {m : Instance n} (p : Placement m) : CutVertex m → Bool
  | .inl b => !b
  | .inr ⟨i, t⟩ => decide (t.val < (p i).val)

noncomputable def cutWeight {n : ℕ} {m : Instance n}
    (cap : CutVertex m → CutVertex m → ℝ) (side : CutVertex m → Bool) : ℝ :=
  ∑ x, ∑ y, if side x ∧ ¬ side y then cap x y else 0

def ordinaryCut {n : ℕ} {m : Instance n} (side : CutVertex m → Bool) : Prop :=
  side (.inl false) = true ∧ side (.inl true) = false

noncomputable def pairFrequency {n m : ℕ} (x : Fin m → Fin n → Bool)
    (i j : Fin n) (a b : Bool) : ℝ :=
  (∑ r, if x r i = a ∧ x r j = b then (1 : ℝ) else 0) / (m : ℝ)

def displayRank {n : ℕ} (k : ℕ) (x : Fin n → Bool)
    (row : Fin n) (pos : ℕ) : ℕ :=
  let start := if x row then k else 0
  if pos < start then 2*k*row.val + pos
  else if pos < start+k then 2*k*n + pos-start
  else 2*k*n + k + 2*k*row.val + pos

end MotifConsensus
