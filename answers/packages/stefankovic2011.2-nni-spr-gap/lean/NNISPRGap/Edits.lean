module

public import NNISPRGap.Observations
public import NNISPRGap.Prune

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

structure Plan {X R : Type} (D : Classes X R) where
  active : Finset R
  k : R → ℕ
  l : R → ℕ
  size : active.card ≤ 10
  before : ∀ i ∈ active, k i = 1 ∨ k i = 2
  after : ∀ i ∈ active, l i = 1 ∨ l i = 2
  gain : 1/2 ≤ ∑ i ∈ active, ((k i:ℝ)-l i)*D.w i

def credit {X R : Type} {D : Classes X R} (C : Plan D) (i : R) : ℝ :=
  (C.k i:ℝ)-C.l i-1/1000

def charge {X R : Type} {D : Classes X R} {n : ℕ} (C : Plan D) (q : Scale n)
    (x : X) : ℝ :=
  -18*q.s - (if x ≠ D.o then (1:ℝ) else 0)/n -
    3*(n:ℝ)*q.L*(if other D x then 1 else 0) +
    ∑ i ∈ C.active, (if D.A i x then (1:ℝ) else 0)*credit C i*q.L

def realizes {E X R : Type} [Fintype E] {D : Classes X R} {n : ℕ} (C : Plan D)
    (q : Scale n) (f g : Report E X) (a b : E → ℝ) : Prop :=
  shortFit q b ∧ total b ≤ total a + 8*q.s ∧
  (∀ i ∈ C.active, ∀ x, D.A i x → cutRealization f g q.s b x (C.k i) (C.l i)) ∧
    ∀ i ∉ C.active, ∀ x, D.A i x → preserved f g a b x ∨ projection f g q.s a b x

def edit {E X R : Type} [Fintype E] {n : ℕ} (D : Classes X R) (q : Scale n)
    (f g : Report E X) : Prop :=
  ∃ C : Plan D, ∀ a, shortFit q a → (∀ i, a i ≤ q.T) → ∃ b, realizes C q f g a b


end NNISPRGap
