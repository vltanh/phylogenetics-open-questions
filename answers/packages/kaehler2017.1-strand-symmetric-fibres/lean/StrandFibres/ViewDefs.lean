module

public import StrandFibres.Defs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {ι : Type*} [Fintype ι]

def flow (v : ι → ℝ) (A : Table ι) : ι → ℝ := fun j => ∑ i, v i * A i j

def serial (A B : Table ι) : Table ι := fun i => flow (A i) B

def identityTable (ι : Type*) : Table ι := fun i j => if i = j then 1 else 0

def Normal (A : Table ι) : Prop := ∀ i, ∑ j, A i j = 1

def Regular (A : Table ι) : Prop :=
  Normal A ∧ RowIndependent A ∧ ∀ i j, 0 ≤ A i j

def Mixing (A : Table ι) : Prop := ∃ i k j, i ≠ k ∧ A i j ≠ 0 ∧ A k j ≠ 0

def joint (p : ι → ℝ) (A B : Table ι) : Table ι := observation ⟨p,A,B⟩

def Separated {R : Type*} (p : ι → ℝ) (w : R → ι → ℝ) : Prop :=
  ∀ i j, (∀ r, w r i * p j = w r j * p i) → i = j

def Simple (c : Equiv.Perm ι) (p : ι → ℝ) : Prop :=
  ∀ i j, p (c i) * p j = p (c j) * p i → i = j

def intensity (c : Equiv.Perm ι) (p : ι → ℝ) : ℝ :=
  ∑ i, p i ^ 2 / p (c i)

def Supports (c : Equiv.Perm ι) (p q : ι → ℝ) (ρ : Equiv.Perm ι) : Prop :=
  ∀ i, p i = q (ρ i) ∧ p (c i) = q (c (ρ i))

def Aligned (A B : Table ι) (ρ : Equiv.Perm ι) : Prop :=
  ∀ i j, A i j = B (ρ i) j

def Correspond (A B : Table ι) (ρ τ : Equiv.Perm ι) : Prop :=
  ∀ i j, A i j = B (ρ i) (τ j)

end StrandFibres
