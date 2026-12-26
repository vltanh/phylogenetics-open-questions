module

public import SparsePPS.TreeDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

def probability (k : ℕ) (p : ℚ) (x : ℕ) :=
  p^x * (1-p)^(k-x) * (k.choose x : ℚ)

def BinomialCount (P : FiniteLaw) (X : ℕ → ℕ) (k : ℕ) (p : ℚ) :=
  (∀ z ∈ P.support, X z ≤ k) ∧
  ∀ x ≤ k, (∑ z ∈ P.support with X z = x, P.weight z) = probability k p x

structure Insertion where
  valid : ℕ → Finset (ℕ × ℕ)
  next : ℕ → ℕ × ℕ → ℕ
  success : ℕ → ℚ
  loss : ℕ → ℚ

def Regular (K : Insertion) (n H : ℚ) : Prop :=
  (∀ s, 0 ≤ K.success s ∧ K.success s ≤ 1 ∧ ((K.valid s).card = 0 → K.success s = 0)) ∧
  (∀ s, 0 ≤ K.loss s) ∧
  ∀ s, 2*K.loss s ≤ n →
    n*n ≤ 16*((K.valid s).card : ℚ) ∧
    ∃ (donors receivers : Finset ℕ) (size : ℕ → ℚ),
      K.valid s ⊆ donors ×ˢ receivers ∧ 2*(donors.card : ℚ) ≤ 5*n ∧
      (∀ v ∈ receivers, 0 ≤ size v) ∧ (∑ v ∈ receivers, size v) ≤ n*H ∧
      ∀ e ∈ K.valid s, K.loss (K.next s e) ≤ K.loss s + size e.2

def evolve (K : Insertion) (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, s => f s
  | j+1, s => (1-K.success s)*evolve K f j s +
      K.success s * ((∑ e ∈ K.valid s, evolve K f j (K.next s e)) / (K.valid s).card)

def LabelTest (K : Insertion) (n p a b : ℚ) (P : ℕ → FiniteLaw)
    (score err : ℕ → ℕ → ℚ) : Prop :=
  (∀ s, ∀ z ∈ (P s).support, err s z ≤ score s z ∧
    (score s z = 0 ∨ 1 ≤ score s z)) ∧
  ∀ s, 2*K.loss s ≤ n →
    ∃ (k : ℕ) (X : ℕ → ℕ), n ≤ 4*((k : ℚ)+1) ∧ BinomialCount (P s) X k p ∧
      ∀ z ∈ (P s).support, (X z : ℚ) ≤ score s z ∧ err s z ≤ a+b*K.loss s


end SparsePPS
