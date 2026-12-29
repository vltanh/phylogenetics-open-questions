import RefinementPosterior.Defs

set_option autoImplicit false

open scoped BigOperators

namespace RefinementPosteriorChallenge

open RefinementPosterior

/-- Lemma 1: the binary LCA duplication call is complementary to the sorting split. -/
theorem sortingIffNoDup {r : Resolution} {A B : Taxa}
    (hr : Canonical r) (ha : A.Nonempty) (hb : B.Nonempty)
    (hm : A ∪ B ⊆ leaves r) :
    Sorts A B r ↔ ¬ DupCall r A B := by
  sorry

theorem priorTotals {U : Taxa} (hne : U.Nonempty) :
    partitionMass Prior.PDA [] (fun _ _ _ => 1) U = pdaCount U.card ∧
    partitionMass Prior.YHK [] (fun _ _ _ => 1) U = yhkCount U.card := by
  sorry

theorem singlePDA {U A B : Taxa}
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) (hm : A ∪ B ⊆ U) :
    successMass Prior.PDA [] (fun _ _ _ => 1) U A B /
        partitionMass Prior.PDA [] (fun _ _ _ => 1) U =
      (pdaCount A.card : ℚ) * (pdaCount B.card : ℚ) / (pdaCount (A.card + B.card) : ℚ) := by
  sorry

theorem singleYHK {U A B : Taxa}
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) (hm : A ∪ B ⊆ U) :
    successMass Prior.YHK [] (fun _ _ _ => 1) U A B /
        partitionMass Prior.YHK [] (fun _ _ _ => 1) U =
      2 / (((A.card + B.card - 1) * Nat.choose (A.card + B.card) A.card : ℕ) : ℚ) := by
  sorry

theorem singletonMass {p : Prior} {obs : List Observation} {η : SplitFactor} {a : ℕ}
    (hv : ∀ e ∈ obs, ValidObservation e) :
    partitionMass p obs η {a} = ((filters obs {a}).map Observation.likeDup).prod := by
  sorry

theorem insideRecurrence {p : Prior} {obs : List Observation} {η : SplitFactor} {D : Taxa}
    (hv : ∀ e ∈ obs, ValidObservation e) (hη : SymmetricFactor η) (hD : 2 ≤ D.card) :
    partitionMass p obs η D =
      ∑ C ∈ splitSides D,
        let E := D \ C
        omega p obs η D C E * partitionMass p obs η C * partitionMass p obs η E := by
  sorry

/-- The mass of the root part is the quantity used by the sampling step. -/
theorem rootSplitMass {p : Prior} {obs : List Observation} {η : SplitFactor} {D C : Taxa}
    (hv : ∀ e ∈ obs, ValidObservation e) (hη : SymmetricFactor η) (hc : C ∈ splitSides D) :
    (∑ r ∈ refinements D,
      match r with
      | .leaf _ => 0
      | .fork l _ => if leaves l = C then weight p obs η r else 0) =
      omega p obs η D C (D \ C) * partitionMass p obs η C * partitionMass p obs η (D \ C) := by
  sorry

theorem outsideMarginal {p : Prior} {obs : List Observation} {η : SplitFactor}
    {U A B : Taxa} {O : Taxa → ℚ}
    (hv : ∀ e ∈ obs, ValidObservation e) (hη : SymmetricFactor η)
    (ha : A.Nonempty) (hb : B.Nonempty) (hm : A ∪ B ⊆ U)
    (ho : Outside p obs η U O) :
    successMass p obs η U A B = anchoredSuccess p obs η U A B O := by
  sorry

end RefinementPosteriorChallenge
