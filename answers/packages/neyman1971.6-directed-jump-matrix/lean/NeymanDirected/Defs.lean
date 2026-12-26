module

public import Mathlib

@[expose] public section

namespace NeymanDirected

def Stochastic {α : Type*} [Fintype α] (P : Matrix α α ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def RootLaw {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1

def generator {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (rate : ℝ) : Matrix α α ℝ :=
  rate • (R - 1)

noncomputable def kernel {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (rate t : ℝ) : Matrix α α ℝ :=
  NormedSpace.exp (t • generator R rate)

noncomputable def poissonKernel {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (x : ℝ) : Matrix α α ℝ :=
  Real.exp (-x) • ∑' k : ℕ, (x ^ k / (k.factorial : ℝ)) • R ^ k

noncomputable def uniformDestination {α : Type*} [Fintype α] [DecidableEq α] :
    Matrix α α ℝ :=
  fun i j => if i = j then 0 else 1 / ((Fintype.card α : ℝ) - 1)

inductive Cell
  | allDistinct | firstDifferent | secondDifferent | thirdDifferent | allEqual
  deriving DecidableEq, Fintype

def classify {α : Type*} [DecidableEq α] (x : α × α × α) : Cell :=
  if x.1 = x.2.1 then
    if x.1 = x.2.2 then .allEqual else .thirdDifferent
  else if x.1 = x.2.2 then .secondDifferent
  else if x.2.1 = x.2.2 then .firstDifferent
  else .allDistinct

noncomputable def leafMass {α : Type*} [Fintype α]
    (μ : α → ℝ) (out stem sister : Matrix α α ℝ) (x : α × α × α) : ℝ :=
  ∑ i, ∑ j, μ i * out i x.1 * stem i j * sister j x.2.1 * sister j x.2.2

noncomputable def cellMass {α : Type*} [Fintype α] [DecidableEq α]
    (μ : α → ℝ) (out stem sister : Matrix α α ℝ) (h : Cell) : ℝ :=
  ∑ x ∈ (Finset.univ : Finset (α × α × α)).filter (fun x => classify x = h),
    leafMass μ out stem sister x

end NeymanDirected
