import Mathlib

/-!
Finite laws for model-specific, stratified supertree bootstrapping.
All input and tree spaces may differ between loci.  No common substitution
model, sequence alphabet, alignment length, or taxon set is assumed.
-/

noncomputable section
attribute [local instance] Classical.dec
open scoped BigOperators

namespace HeterogeneousBootstrap

-- BEGIN CANONICAL DEFINITIONS

def IsLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

def profile {α β : Type*} [Fintype α]
    (p : α → ℝ) (K : α → β → ℝ) (b : β) : ℝ :=
  ∑ a, p a * K a b

def tensor {ι : Type*} [Fintype ι] {α : ι → Type*}
    (p : (i : ι) → α i → ℝ) (x : (i : ι) → α i) : ℝ :=
  ∏ i, p i (x i)

def assembled {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {β : Type*}
    (p : (i : ι) → α i → ℝ)
    (S : ((i : ι) → α i) → β → ℝ) (b : β) : ℝ :=
  ∑ x, tensor p x * S x b

def direct {ι : Type*} [Fintype ι] {α τ : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (τ i)] {β : Type*}
    (p : (i : ι) → α i → ℝ)
    (K : (i : ι) → α i → τ i → ℝ)
    (S : ((i : ι) → τ i) → β → ℝ) (b : β) : ℝ :=
  ∑ x, tensor p x * (∑ t, (∏ i, K i (x i) (t i)) * S t b)

def expectation {α : Type*} [Fintype α] (p h : α → ℝ) : ℝ :=
  ∑ a, p a * h a

def overlap {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, min (p a) (q a)

def tv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  1 - overlap p q

def BoundedTest {α : Type*} (h : α → ℝ) : Prop :=
  ∀ a, 0 ≤ h a ∧ h a ≤ 1

def radius {ι : Type*} [Fintype ι] (ε : ι → ℝ) : ℝ :=
  1 - ∏ i, (1 - ε i)

def bernoulli (d : ℝ) (b : Bool) : ℝ :=
  if b then d else 1 - d

def offZero {ι : Type*} (x : ι → Bool) : ℝ := by
  classical
  exact if x = (fun _ => false) then 0 else 1

-- END CANONICAL DEFINITIONS

end HeterogeneousBootstrap
