import SparseSPIn.Defs

noncomputable section
open scoped BigOperators Classical

namespace SparseSPIn

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Sample (α : Type*) (N : ℕ) := Fin N → α

def iidWeight (p : α → ℝ) (N : ℕ) (x : Sample α N) : ℝ := ∏ t, p (x t)

def iidMean (p : α → ℝ) (N : ℕ) (f : Sample α N → ℝ) : ℝ :=
  ∑ x, iidWeight p N x * f x

def rawCount {N : ℕ} (x : Sample α N) (a : α) : ℝ :=
  ∑ t, if x t = a then 1 else 0

def frequency {N : ℕ} (x : Sample α N) (a : α) : ℝ := rawCount x a / N

def empiricalLoss (p : α → ℝ) {N : ℕ} (x : Sample α N) : ℝ :=
  ∑ a, (frequency x a - p a) ^ 2

def PairBad (p : α → ℝ) (ε : ℝ) {N : ℕ} (x : Sample α N) : Prop :=
  ∃ a b, ε < |(frequency x a - frequency x b) - (p a - p b)|

def blockRisk (p : α → ℝ) (N : ℕ) (ε : ℝ) : ℝ := by
  classical
  exact iidMean p N (fun x => if PairBad p ε x then 1 else 0)

def eventMass (q : α → ℝ) (Bad : α → Prop) : ℝ := by
  classical
  exact ∑ a, q a * (if Bad a then 1 else 0)

def eventCount (Bad : α → Prop) {B : ℕ} (x : Sample α B) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => Bad (x i)).card

def manyBadRisk (q : α → ℝ) (Bad : α → Prop) (B k : ℕ) : ℝ :=
  iidMean q B (fun x => if k ≤ eventCount Bad x then 1 else 0)

def IsMedian {B : ℕ} (r : ℕ) (v : Fin B → ℝ) (m : ℝ) : Prop :=
  (Finset.univ.filter fun i => v i < m).card ≤ r ∧
  (Finset.univ.filter fun i => m < v i).card ≤ r

def MedianPairs {B : ℕ} (r : ℕ) (v : Fin B → α → ℝ)
    (m : α → α → ℝ) : Prop :=
  ∀ a b, IsMedian r (fun i => v i a - v i b) (m a b)

def Accepted (R : α → α → Prop) (m : α → α → ℝ) (ε : ℝ) : Prop :=
  ∀ a b, R a b → |m a b| ≤ ε

def SymmetricFor (R : α → α → Prop) (p : α → ℝ) : Prop :=
  ∀ a b, R a b → p a = p b

def PairClose (p : α → ℝ) (m : α → α → ℝ) (ε : ℝ) : Prop :=
  ∀ a b, |m a b - (p a - p b)| ≤ ε

def firstAccepted (J : ℕ) (R : Fin (J + 1) → α → α → Prop)
    (m : α → α → ℝ) (ε : ℝ)
    (h : ∃ j, Accepted (R j) m ε) : Fin (J + 1) := by
  classical
  exact (Finset.univ.filter fun j => Accepted (R j) m ε).min'
    (by obtain ⟨j, hj⟩ := h; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

def selectClass (J : ℕ) (R : Fin (J + 1) → α → α → Prop)
    (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (m : α → α → ℝ) (ε : ℝ) : Fin (J + 1) :=
  firstAccepted J R m ε
    ⟨Fin.last J, fun a b h => False.elim (hfree a b h)⟩

def selectionRisk (p : α → ℝ) (N B J : ℕ)
    (R : Fin (J + 1) → α → α → Prop)
    (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) B → α → α → ℝ) (ε : ℝ) (j : Fin (J + 1)) : ℝ :=
  iidMean (iidWeight p N) B (fun x =>
    if selectClass J R hfree (med x) ε ≠ j then 1 else 0)

def overfitRisk (p : α → ℝ) (N B J : ℕ)
    (R : Fin (J + 1) → α → α → Prop)
    (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) B → α → α → ℝ) (ε : ℝ) (j : Fin (J + 1)) : ℝ :=
  iidMean (iidWeight p N) B (fun x =>
    if j < selectClass J R hfree (med x) ε then 1 else 0)

end SparseSPIn
