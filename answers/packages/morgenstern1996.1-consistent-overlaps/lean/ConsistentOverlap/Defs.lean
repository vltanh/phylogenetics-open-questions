module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ConsistentOverlap

noncomputable section

structure Witness where
  row : ℕ
  first : ℤ
  last : ℤ
  displacement : ℤ
  reward : ℝ

def Witness.valid (e : Witness) : Prop := e.first ≤ e.last ∧ 0 ≤ e.reward

def Witness.maps (e : Witness) (p q : ℤ) : Prop :=
  e.first ≤ p ∧ p ≤ e.last ∧ q = p + e.displacement

def ordered (R : ℤ → ℤ → Prop) : Prop :=
  ∀ p q p' q', R p q → R p' q' → (p = p' → q = q') ∧ (p < p' → q < q')

def unionMap {ι : Type*} (W : ι → Witness) (H : Finset ι) (row : ℕ) (p q : ℤ) : Prop :=
  ∃ i ∈ H, (W i).row = row ∧ (W i).maps p q

def columnEmbedding {ι : Type*} (W : ι → Witness) (H : Finset ι) : Prop :=
  ∃ (reference : ℤ → ℤ) (rows : ℕ → ℤ → ℤ),
    StrictMono reference ∧ (∀ w, StrictMono (rows w)) ∧
    ∀ i ∈ H, ∀ p q, (W i).maps p q → reference p = rows (W i).row q

def reward {ι : Type*} (W : ι → Witness) (H : Finset ι) : ℝ := ∑ i ∈ H, (W i).reward

def bestForRow {ι : Type*} (W : ι → Witness) (library chosen : Finset ι) (w : ℕ) : Prop :=
  chosen ⊆ library ∧ (∀ i ∈ chosen, (W i).row = w) ∧ ordered (unionMap W chosen w) ∧
  ∀ E ⊆ library, (∀ i ∈ E, (W i).row = w) → ordered (unionMap W E w) →
    reward W E ≤ reward W chosen

structure Block where
  first : ℤ
  last : ℤ
  displacement : ℤ

def Block.before (A B : Block) : Prop :=
  A.last < B.first ∧ A.last + A.displacement < B.first + B.displacement

def candidate {ι : Type*} (W : ι → Witness) (library : Finset ι) (row : ℕ) (B : Block) : Prop :=
  B.first ≤ B.last ∧
    (∃ e ∈ library, (W e).row = row ∧ (W e).displacement = B.displacement ∧
      (W e).first = B.first) ∧
    ∃ e ∈ library, (W e).row = row ∧ (W e).displacement = B.displacement ∧
      (W e).last = B.last

def contains (row : ℕ) (B : Block) (e : Witness) : Prop :=
  e.row = row ∧ e.displacement = B.displacement ∧ B.first ≤ e.first ∧ e.last ≤ B.last

def blockWitnesses {ι : Type*} (W : ι → Witness) (library : Finset ι) (row : ℕ) (B : Block) :
    Finset ι := by
  classical
  exact library.filter (fun i => contains row B (W i))

def chainScore {ι : Type*} (W : ι → Witness) (library : Finset ι) (row : ℕ)
    (chain : List Block) : ℝ :=
  (chain.map (fun b => reward W (blockWitnesses W library row b))).sum

def conflict (e f : Witness) : Prop := ¬ ordered (fun p q => e.maps p q ∨ f.maps p q)

def cover {ι : Type*} (W : ι → Witness) (left right dropped : Finset ι) : Prop :=
  ∀ i ∈ left, ∀ j ∈ right, conflict (W i) (W j) → i ∈ dropped ∨ j ∈ dropped

def cutCost {ι : Type*} [DecidableEq ι] (W : ι → Witness)
    (left right sourceSide : Finset ι) (penalty : ℝ) : ℝ := by
  classical
  let crossings : ℕ := ∑ i ∈ left ∩ sourceSide,
    ((right \ sourceSide).filter (fun j => conflict (W i) (W j))).card
  exact reward W (left \ sourceSide) + reward W (right ∩ sourceSide) +
    penalty * (crossings : ℝ)

def sharpWitness : Fin 2 → Witness :=
  ![⟨2, 0, 0, 0, 1⟩, ⟨2, 0, 0, 1, 1⟩]

abbrev Position {n : ℕ} (lengths : Fin n → ℕ) := Sigma (fun i => Fin (lengths i))

def succession {n : ℕ} (lengths : Fin n → ℕ) (E : Setoid (Position lengths))
    (a b : Quotient E) : Prop :=
  ∃ x y : Position lengths, x.1 = y.1 ∧ x.2.val + 1 = y.2.val ∧
    Quotient.mk E x = a ∧ Quotient.mk E y = b

end
end ConsistentOverlap
