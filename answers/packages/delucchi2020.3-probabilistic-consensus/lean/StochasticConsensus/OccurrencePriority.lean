import Mathlib

/-! Occurrence-indexed priority consensus. The fixed linear order records
a persistent priority seed on distinct occurrence IDs, not tree values. -/

namespace StochasticConsensusOccurrence
variable {I S R : Type*} [LinearOrder I]

noncomputable def winner (A : Finset I) (hA : A.Nonempty) : I :=
  A.min' hA

noncomputable def select (P : I → S) (A : Finset I)
    (hA : A.Nonempty) : S :=
  P (winner A hA)

theorem winner_mem (A : Finset I) (hA : A.Nonempty) :
    winner A hA ∈ A := by
  simpa only [winner] using Finset.min'_mem A hA

theorem winner_le (A : Finset I) (hA : A.Nonempty)
    (i : I) (hi : i ∈ A) : winner A hA ≤ i := by
  simpa only [winner] using Finset.min'_le A i hi

theorem winner_union (A B : Finset I)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hU : (A ∪ B).Nonempty) :
    winner (A ∪ B) hU =
      min (winner A hA) (winner B hB) := by
  classical
  apply le_antisymm
  · apply le_min
    · apply winner_le
      exact Finset.mem_union.mpr (Or.inl (winner_mem A hA))
    · apply winner_le
      exact Finset.mem_union.mpr (Or.inr (winner_mem B hB))
  · change min (winner A hA) (winner B hB) ≤ (A ∪ B).min' hU
    refine Finset.le_min' (A ∪ B) hU _ ?_
    intro i hi
    rcases Finset.mem_union.mp hi with hiA | hiB
    · exact le_trans (min_le_left _ _) (winner_le A hA i hiA)
    · exact le_trans (min_le_right _ _) (winner_le B hB i hiB)

theorem select_in_profile (P : I → S) (A : Finset I)
    (hA : A.Nonempty) :
    ∃ i ∈ A, select P A hA = P i := by
  exact ⟨winner A hA, winner_mem A hA, rfl⟩

theorem select_natural (f : S → R) (P : I → S)
    (A : Finset I) (hA : A.Nonempty) :
    f (select P A hA) =
      select (fun i => f (P i)) A hA := by
  rfl

theorem select_pareto (feature : S → Prop) (P : I → S)
    (A : Finset I) (hA : A.Nonempty)
    (h : ∀ i ∈ A, feature (P i)) :
    feature (select P A hA) := by
  exact h (winner A hA) (winner_mem A hA)

theorem select_union (P : I → S) (A B : Finset I)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hU : (A ∪ B).Nonempty) :
    select P (A ∪ B) hU =
      P (min (winner A hA) (winner B hB)) := by
  change P (winner (A ∪ B) hU) = _
  rw [winner_union A B hA hB hU]

end StochasticConsensusOccurrence
