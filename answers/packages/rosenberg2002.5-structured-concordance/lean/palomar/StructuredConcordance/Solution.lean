import StructuredConcordance.Core

open scoped BigOperators
open StructuredConcordance

namespace StructuredConcordanceChallenge

/-- Equal migration intensity for every labeled representative of a count state. -/
theorem migration_rate {I D C : Type*} [Fintype I] [DecidableEq D] [DecidableEq C]
    (position : I → D) (typeOf : I → C) (d : D) (c : C) (m : ℝ) :
    (∑ _i ∈ occupants position typeOf d c, m) = count position typeOf d c * m := by
  apply StructuredConcordance.migration_rate <;> assumption

/-- One coalescence clock for each unordered pair of lineages of one type. -/
theorem within_type_rate {I D C : Type*} [Fintype I] [LinearOrder I]
    [DecidableEq D] [DecidableEq C]
    (position : I → D) (typeOf : I → C) (d : D) (c : C) (rate : ℝ) :
    (∑ _ij ∈ pairsWithin (occupants position typeOf d c), rate) =
      ((count position typeOf d c).choose 2 : ℝ) * rate := by
  apply StructuredConcordance.within_type_rate <;> assumption

/-- One coalescence clock for each pair of lineages drawn from distinct types. -/
theorem between_type_rate {I D C : Type*} [Fintype I] [DecidableEq D] [DecidableEq C]
    (position : I → D) (typeOf : I → C) (d : D) (c f : C) (hDistinct : c ≠ f) (rate : ℝ) :
    (∑ _ij ∈ (occupants position typeOf d c).product (occupants position typeOf d f), rate) =
      ((count position typeOf d c * count position typeOf d f : ℕ) : ℝ) * rate := by
  apply StructuredConcordance.between_type_rate <;> assumption

/-- The independent demographic boundary kernel depends only on the type-by-deme counts. -/
theorem boundary_invariant {I D E C : Type*} [Fintype I] [Fintype D] [Fintype E] [Fintype C]
    [DecidableEq D] [DecidableEq E] [DecidableEq C]
    (position position' : I → D) (typeOf typeOf' : I → C)
    (kernel : D → E → ℝ) (target : E → C → ℕ)
    (hCounts : ∀ d c, count position typeOf d c = count position' typeOf' d c) :
    countBoundary position typeOf kernel target = countBoundary position' typeOf' kernel target := by
  apply StructuredConcordance.boundary_invariant <;> assumption

/-- Summing the labeled forward operator over count blocks commutes with the reduced generator. -/
theorem forward_lumping {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (project : S → T) (q : S → S → ℝ) (r : T → T → ℝ) (p : S → ℝ)
    (hRates : ∀ s t,
      (∑ u ∈ Finset.univ.filter (fun u => project u = t), q s u) = r (project s) t) :
    pushCount project (forward p q) = forward (pushCount project p) r := by
  apply StructuredConcordance.forward_lumping <;> assumption

/-- A cross-species clade with only some of that species obstructs its monophyly. -/
theorem monophyly_obstruction {I : Type*} (species formed : Set I)
    (a b c : I)
    (haS : a ∈ species) (haF : a ∈ formed) (hbS : b ∈ species) (hbF : b ∉ formed)
    (hcF : c ∈ formed) (hcS : c ∉ species) :
    ¬ (species ⊆ formed ∨ formed ⊆ species ∨ Disjoint species formed) := by
  apply StructuredConcordance.monophyly_obstruction <;> assumption

/-- All weak compositions of size at most the sample count are counted by stars and bars. -/
theorem occupancy_count (D N : ℕ) :
    ((Finset.univ : Finset (Fin D → Fin (N + 1))).filter
        (fun a => (∑ i, (a i).val) ≤ N)).card = (N + D).choose D := by
  apply StructuredConcordance.occupancy_count <;> assumption

end StructuredConcordanceChallenge
