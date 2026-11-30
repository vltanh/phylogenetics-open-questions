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
  sorry

theorem winner_le (A : Finset I) (hA : A.Nonempty)
    (i : I) (hi : i ∈ A) : winner A hA ≤ i := by
  sorry

theorem winner_union (A B : Finset I)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hU : (A ∪ B).Nonempty) :
    winner (A ∪ B) hU =
      min (winner A hA) (winner B hB) := by
  sorry

theorem select_in_profile (P : I → S) (A : Finset I)
    (hA : A.Nonempty) :
    ∃ i ∈ A, select P A hA = P i := by
  sorry

theorem select_natural (f : S → R) (P : I → S)
    (A : Finset I) (hA : A.Nonempty) :
    f (select P A hA) =
      select (fun i => f (P i)) A hA := by
  sorry

theorem select_pareto (feature : S → Prop) (P : I → S)
    (A : Finset I) (hA : A.Nonempty)
    (h : ∀ i ∈ A, feature (P i)) :
    feature (select P A hA) := by
  sorry

theorem select_union (P : I → S) (A B : Finset I)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hU : (A ∪ B).Nonempty) :
    select P (A ∪ B) hU =
      P (min (winner A hA) (winner B hB)) := by
  sorry

end StochasticConsensusOccurrence
