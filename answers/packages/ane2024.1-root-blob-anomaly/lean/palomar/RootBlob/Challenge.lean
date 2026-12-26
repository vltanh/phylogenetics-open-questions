import Mathlib

/-! Algebraic star-core quartet model. The stochastic interpretation is documented in the paper.
This module contains no assertion identifying an arbitrary network with this model. -/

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

/-- The quartet probability after grouping the allocations with occupancy types 2+2 and 2+1+1.
The four-label stochastic derivation of this formula is supplied in the manuscript and checked
against direct exact enumeration, rather than formalized as a probability space. -/
def allocationCF {ι : Type*} [Fintype ι] (r g d : ι → ℝ) : ℝ :=
  1 / 3 + (2 / 3) *
    ((∑ i, r i * (∑ j, (g i * d j - g j * d i)) ^ 2) - wedge r g d / 2)

def starCF {ι : Type*} [Fintype ι] (r g d : ι → ℝ) : ℝ :=
  1 / 3 + (2 / 3) *
    (energy r g d - (selfMoment r g * selfMoment r d - (crossMoment r g d) ^ 2))

end RootBlob

namespace RootBlobChallenge

open RootBlob
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

theorem allocationCF_eq_starCF (r g d : ι → ℝ)
    (hg : ∑ i, g i = 1) (hd : ∑ i, d i = 1) :
    allocationCF r g d = starCF r g d := by
  sorry

theorem certificate_identity (r g d : ι → ℝ) :
    starCF r g d - 1 / 3 = (2 / 3) *
      ((1 - selfMoment r g) * energy r g d +
        (crossMoment r g d - selfMoment r g) ^ 2) := by
  sorry

theorem allocationCF_nonanomalous (r g d : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (hg : probabilityVector g) (hd : probabilityVector d) :
    1 / 3 ≤ allocationCF r g d := by
  sorry

theorem starCF_lower_bound (r g d : ι → ℝ) :
    1 / 3 + (2 / 3) * (1 - selfMoment r g) * energy r g d ≤ starCF r g d := by
  sorry

theorem starCF_strict (r g d : ι → ℝ)
    (hA : selfMoment r g < 1) (hL : 0 < energy r g d) :
    1 / 3 < starCF r g d := by
  sorry

theorem identical_exits (r g : ι → ℝ) : starCF r g g = 1 / 3 := by
  sorry

theorem mixture_nonanomalous {κ : Type*} [Fintype κ] (w q : κ → ℝ)
    (hw : probabilityVector w) (hq : ∀ k, 1 / 3 ≤ q k) :
    1 / 3 ≤ ∑ k, w k * q k := by
  sorry

theorem coupling_monotone {κ : Type*} [Fintype κ] (w base target : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : ∀ k, base k ≤ target k) :
    (∑ k, w k * base k) ≤ ∑ k, w k * target k := by
  sorry

end RootBlobChallenge
