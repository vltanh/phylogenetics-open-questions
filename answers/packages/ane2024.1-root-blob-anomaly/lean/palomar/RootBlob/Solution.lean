import RootBlob.Main

noncomputable section

namespace RootBlobChallenge

open RootBlob
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

theorem allocationCF_eq_starCF (r g d : ι → ℝ)
    (hg : ∑ i, g i = 1) (hd : ∑ i, d i = 1) :
    allocationCF r g d = starCF r g d := by
  exact RootBlob.allocationCF_eq_starCF r g d hg hd

theorem certificate_identity (r g d : ι → ℝ) :
    starCF r g d - 1 / 3 = (2 / 3) *
      ((1 - selfMoment r g) * energy r g d +
        (crossMoment r g d - selfMoment r g) ^ 2) := by
  exact RootBlob.certificate_identity r g d

theorem allocationCF_nonanomalous (r g d : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (hg : probabilityVector g) (hd : probabilityVector d) :
    1 / 3 ≤ allocationCF r g d := by
  exact RootBlob.allocationCF_nonanomalous r g d hr0 hr1 hg hd

theorem starCF_lower_bound (r g d : ι → ℝ) :
    1 / 3 + (2 / 3) * (1 - selfMoment r g) * energy r g d ≤ starCF r g d := by
  exact RootBlob.starCF_lower_bound r g d

theorem starCF_strict (r g d : ι → ℝ)
    (hA : selfMoment r g < 1) (hL : 0 < energy r g d) :
    1 / 3 < starCF r g d := by
  exact RootBlob.starCF_strict r g d hA hL

theorem identical_exits (r g : ι → ℝ) : starCF r g g = 1 / 3 := by
  exact RootBlob.identical_exits r g

theorem mixture_nonanomalous {κ : Type*} [Fintype κ] (w q : κ → ℝ)
    (hw : probabilityVector w) (hq : ∀ k, 1 / 3 ≤ q k) :
    1 / 3 ≤ ∑ k, w k * q k := by
  exact RootBlob.mixture_nonanomalous w q hw hq

theorem coupling_monotone {κ : Type*} [Fintype κ] (w base target : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : ∀ k, base k ≤ target k) :
    (∑ k, w k * base k) ≤ ∑ k, w k * target k := by
  exact RootBlob.coupling_monotone w base target hw h

end RootBlobChallenge
