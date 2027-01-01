module

public import NNISPRGap.Scale

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

structure Classes (X R : Type) where
  o : X
  A : R → X → Prop
  w : R → ℝ
  range : ∀ i, w i ∈ Set.Icc (0:ℝ) (3/2)
  excl : ∀ i, ¬ A i o
  disj : ∀ x i j, A i x → A j x → i = j

def other {X R : Type} (D : Classes X R) (x : X) : Prop :=
  x ≠ D.o ∧ ∀ i, ¬ D.A i x

def good {X R : Type} {n N : ℕ} (D : Classes X R) (q : Scale n) (d : Fin N → X) : Prop :=
  (∀ i, |tally (D.A i) d - N*q.s*D.w i| ≤ N*q.s/10000) ∧
    tally (other D) d ≤ N*q.s/(10000*n)

def regular {E X R : Type} [Fintype E] (n : ℕ) (D : Classes X R) (f : Report E X) : Prop :=
  reads f ∧ reachable n f ∧ isolated f D.o 0

def gap {n : ℕ} (q : Scale n) (N : ℕ) : ℝ := N*q.s*q.L/8

def shortFit {n : ℕ} {E : Type} [Fintype E] (q : Scale n) (a : E → ℝ) : Prop :=
  legal a ∧ (∀ i, q.δ ≤ a i) ∧ total a ≤ q.H


end NNISPRGap
