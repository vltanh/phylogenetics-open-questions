import Mathlib

/-! Finite likelihood, finite iid sampling, and distances used by the draft. -/

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

def IsLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

def size {α : Type*} [Fintype α] (c : α → ℕ) : ℕ := ∑ a, c a

def empirical {α : Type*} [Fintype α] (c : α → ℕ) (a : α) : ℝ :=
  (c a : ℝ) / size c

def likelihood {α : Type*} [Fintype α] (c : α → ℕ) (q : α → ℝ) : ℝ :=
  ∏ a, q a ^ c a

def pearson {α : Type*} [Fintype α] (p h : α → ℝ) : ℝ :=
  ∑ a, (h a - p a) ^ 2 / p a

def l1 {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := ∑ a, |p a - q a|

def rootRatio {α : Type*} (p q : α → ℝ) (a : α) : ℝ :=
  Real.sqrt (q a / p a)

def hellingerSq {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * (rootRatio p q a - 1) ^ 2

universe u

/-- A sample is an ordered tuple, defined recursively to make the iid sum explicit. -/
def Sample (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => α × Sample α n

def counts {α : Type*} [DecidableEq α] : {n : ℕ} → Sample α n → α → ℕ
  | 0, _, _ => 0
  | _ + 1, w, a => (if w.1 = a then 1 else 0) + counts w.2 a

/-- The actual finite iid expectation, with no moment assumptions. -/
def expect {α : Type*} [Fintype α] (p : α → ℝ) :
    (n : ℕ) → (Sample α n → ℝ) → ℝ
  | 0, f => f PUnit.unit
  | n + 1, f => ∑ a, p a * expect p n (fun w => f (a, w))

def probability {α : Type*} [Fintype α] (p : α → ℝ) (n : ℕ)
    (event : Sample α n → Prop) : ℝ := by
  classical
  exact expect p n (fun w => if event w then 1 else 0)

/-- Failure means that some member of the wrong-model class beats the true law.
It contains every wrong maximum-likelihood choice, including ties. -/
def badFit {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (wrong : (α → ℝ) → Prop) {n : ℕ} (w : Sample α n) : Prop :=
  ∃ q, wrong q ∧ likelihood (counts w) p ≤ likelihood (counts w) q

end
end ShrinkingEdge
