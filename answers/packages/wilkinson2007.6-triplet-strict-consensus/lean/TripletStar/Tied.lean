module

public import TripletStar.Small
public import TripletStar.TiedDefs
public import TripletStar.WeightedDefs

public section
namespace TripletStar

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem tied_example :
    (∀ t ∈ [tieA, tieB, tieC, tieW], Valid t ∧ Proper t ∧ leaves t = 31) ∧
    [tieA, tieB, tieC, tieW].Pairwise (fun t u => ¬ SameTopology t u) ∧
    (∀ t ∈ [tieA, tieB, tieC], ¬ Displays t (1, 3, 2)) ∧ Displays tieW (1, 3, 2) ∧
    ([tieA, tieB, tieC, tieW].map (localFit tieA tieB tieC)) = [15, 15, 14, 15] ∧
    ∀ t, Valid t → leaves t = 31 → localFit tieA tieB tieC t ≤ 15 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · unfold SameTopology
    decide +kernel
  · intro t ht hfull
    have h := covered t ht (by rw [hfull]; decide)
    rw [hfull] at h
    have all : ∀ x ∈ cover 31, commonDigits (signatureOf tieA) x +
        commonDigits (signatureOf tieB) x + commonDigits (signatureOf tieC) x ≤ 15 := by
      decide +kernel
    simp only [localFit, agreement_eq]
    exact all _ h

end TripletStar
