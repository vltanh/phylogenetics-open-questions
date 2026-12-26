import Mathlib
open scoped BigOperators
namespace NonnegativeOLS

def Row {ι : Type*} (P Z : Finset ι) (R : ι → ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ P, R i j) + ∑ j ∈ Z, R i j

structure Block (ι : Type*) [DecidableEq ι] where
  pos : Finset ι
  zero : Finset ι
  disjoint : Disjoint pos zero
  size : ι → ℝ
  R : ι → ι → ℝ
  size_nonneg : ∀ i ∈ pos, 0 ≤ size i
  symm : ∀ i j, R i j = R j i
  diag : ∀ i, R i i = 0
  row_nonpos : ∀ i ∈ pos ∪ zero, Row pos zero R i ≤ 0
  positive_row : ∀ i ∈ pos, Row pos zero R i = 0
  pair_bound : ∀ i ∈ pos ∪ zero, ∀ j ∈ pos ∪ zero, i ≠ j →
    Row pos zero R i + Row pos zero R j ≤ 2 * R i j
  zero_nonneg : ∀ i ∈ zero, ∀ j ∈ zero, 0 ≤ R i j
  triangle : ∀ z ∈ zero, ∀ p ∈ pos, ∀ q ∈ pos, p ≠ q →
    R p q ≤ size q * R z p + size p * R z q

def inner {κ : Type*} [Fintype κ] (r c : κ → ℝ) : ℝ := ∑ k, r k * c k
def predict {κ ε : Type*} [Fintype ε] (c : ε → κ → ℝ) (w : ε → ℝ) (k : κ) : ℝ :=
  ∑ e, w e * c e k
def loss {κ : Type*} [Fintype κ] (d t : κ → ℝ) : ℝ := ∑ k, (d k - t k)^2

def Witness {ι : Type*} [DecidableEq ι] (g : ℝ) : Prop :=
  g = 0 ∨ ∃ (b : Block ι) (A B : Finset ι),
    A ⊆ b.pos ∪ b.zero ∧ B ⊆ b.pos ∪ b.zero ∧
    g = ∑ i ∈ A, ∑ j ∈ B, b.R i j

def tripleLoss (a b c : ℝ) : ℝ :=
  (1-a-b)^2 + (1-a-c)^2 + (3-b-c)^2

noncomputable def quartetLoss (a b c d e f : ℝ) : ℝ :=
  (2-a)^2 + (2-b)^2 + (3/2-c)^2 + (3/2-d)^2 + (3/2-e)^2 + (3/2-f)^2

end NonnegativeOLS
