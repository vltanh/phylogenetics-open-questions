module

public import NNISPRGap.Source

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def failureBound {n : ℕ} (q : Scale n) (N : ℕ) : ℝ :=
  Real.exp (-((N:ℝ)*q.s)/(20000000000*n))

def abundant {n : ℕ} (q : Scale n) (N : ℕ) : Prop :=
  100000000000*(n:ℝ)^2 ≤ (N:ℝ)*q.s

def singleTail {n : ℕ} (q : Scale n) (N : ℕ) : ℝ :=
  Real.exp (-((N:ℝ)*q.s)/(10000000000*n))


end NNISPRGap
