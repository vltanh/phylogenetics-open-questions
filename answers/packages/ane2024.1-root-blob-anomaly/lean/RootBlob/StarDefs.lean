module

public import RootBlob.Defs

@[expose] public section

noncomputable section
open scoped BigOperators

namespace RootBlob

def probabilityVector {ι : Type*} [Fintype ι] (g : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ g i) ∧ ∑ i, g i = 1

def selfMoment {ι : Type*} [Fintype ι] (r g : ι → ℝ) : ℝ :=
  ∑ i, r i * (g i) ^ 2

def crossMoment {ι : Type*} [Fintype ι] (r g d : ι → ℝ) : ℝ :=
  ∑ i, r i * g i * d i

def energy {ι : Type*} [Fintype ι] (r g d : ι → ℝ) : ℝ :=
  ∑ i, r i * (g i - d i) ^ 2

def wedge {ι : Type*} [Fintype ι] (r g d : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, r i * r j * (g i * d j - g j * d i) ^ 2

/-- The quartet probability after grouping the allocations with occupancy types 2+2 and 2+1+1. -/
def allocationCF {ι : Type*} [Fintype ι] (r g d : ι → ℝ) : ℝ :=
  1 / 3 + (2 / 3) *
    ((∑ i, r i * (∑ j, (g i * d j - g j * d i)) ^ 2) - wedge r g d / 2)

def starCF {ι : Type*} [Fintype ι] (r g d : ι → ℝ) : ℝ :=
  1 / 3 + (2 / 3) *
    (energy r g d - (selfMoment r g * selfMoment r d - (crossMoment r g d) ^ 2))

end RootBlob
