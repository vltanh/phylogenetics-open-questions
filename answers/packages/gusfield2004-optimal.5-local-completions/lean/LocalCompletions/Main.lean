import LocalCompletions.Defs

open scoped BigOperators

namespace LocalCompletions

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [LinearOrder C]

/-- The possible edge test uses a system of distinct row representatives. -/
theorem matching_characterizes_possible_conflict
    (U : Partial R C) (i j : C) (hne : i ≠ j) :
    PossibleConflict U i j ↔
      ∃ witness : Fin 3 → R, Function.Injective witness ∧
        ∀ k, Allows (U (witness k) i) (required k).1 ∧
          Allows (U (witness k) j) (required k).2 := by
  sorry

/-- A partition cutting no possible edge splits feasibility into independent blocks. -/
theorem feasible_by_blocks {B : Type*} (U : Partial R C) (block : C → B)
    (hblock : ∀ i j, PossibleConflict U i j → block i = block j) :
    Satisfiable U ↔ ∀ b, Satisfiable (blockProjection U block b) := by
  sorry

/-- Gluing optimal local completions gives a global optimum and adds their costs. -/
theorem optimum_by_blocks {B : Type*} [Fintype B] [DecidableEq B]
    (U : Partial R C) (block : C → B)
    (hblock : ∀ i j, PossibleConflict U i j → block i = block j)
    («local» : ∀ b : B, Complete R {i : C // block i = b})
    (hlocal : ∀ b, Optimal (blockProjection U block b) («local» b)) :
    Optimal U (glued block «local») ∧
      gallCount (glued block «local») = ∑ b, gallCount («local» b) := by
  sorry

/-- A row core may keep one representative per maximal observed partial type. -/
theorem feasible_by_row_core (U : Partial R C) (K : Finset R)
    (rep : R → {r : R // r ∈ K}) (hrep : ∀ r, RowExtension U (rep r).1 r) :
    Satisfiable U ↔ Satisfiable (rowProjection U K) := by
  sorry

/-- Giving omitted rows their representative's completed pattern retains the minimum cost.
The representative map fixes all retained row positions. -/
theorem optimum_by_row_core (U : Partial R C) (K : Finset R)
    (rep : R → {r : R // r ∈ K}) (hrep : ∀ r, RowExtension U (rep r).1 r)
    (hfix : ∀ r : {r : R // r ∈ K}, rep r.1 = r)
    (X : Complete {r : R // r ∈ K} C) (hX : Optimal (rowProjection U K) X) :
    Optimal U (fun r i => X (rep r) i) ∧
      gallCount (fun r i => X (rep r) i) = gallCount X := by
  sorry

/-- A monotone retraction collapses only adjacent runs. The observations must agree
at every original position and its representative. -/
theorem feasible_by_site_runs (U : Partial R C) (K : Finset C)
    (rep : C → {i : C // i ∈ K})
    (hfix : ∀ i : {i : C // i ∈ K}, rep i.1 = i)
    (hmono : Monotone (fun i => (rep i).1))
    (hobs : ∀ r i, U r (rep i).1 = U r i) :
    Satisfiable U ↔ Satisfiable (siteProjection U K) := by
  sorry

/-- An optimal compressed completion expands to an optimum in the original order. -/
theorem optimum_by_site_runs (U : Partial R C) (K : Finset C)
    (rep : C → {i : C // i ∈ K})
    (hfix : ∀ i : {i : C // i ∈ K}, rep i.1 = i)
    (hmono : Monotone (fun i => (rep i).1))
    (hobs : ∀ r i, U r (rep i).1 = U r i)
    (X : Complete R {i : C // i ∈ K}) (hX : Optimal (siteProjection U K) X) :
    Optimal U (fun r i => X r (rep i)) ∧
      gallCount (fun r i => X r (rep i)) = gallCount X := by
  sorry

end LocalCompletions
