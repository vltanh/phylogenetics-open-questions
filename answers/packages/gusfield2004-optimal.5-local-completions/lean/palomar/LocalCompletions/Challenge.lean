import Mathlib

open scoped BigOperators

namespace LocalCompletionsChallenge

abbrev Partial (R C : Type*) := R → C → Option Bool
abbrev Complete (R C : Type*) := R → C → Bool

variable {R C : Type*}

def Allows (observed : Option Bool) (b : Bool) : Prop :=
  ∀ a, observed = some a → a = b

def Completes (U : Partial R C) (X : Complete R C) : Prop :=
  ∀ r i, Allows (U r i) (X r i)

/-- The all-zero root supplies the fourth pattern. -/
def required (k : Fin 3) : Bool × Bool :=
  if k = 0 then (false, true) else if k = 1 then (true, false) else (true, true)

def Conflict (X : Complete R C) (i j : C) : Prop :=
  ∀ k : Fin 3, ∃ r, (X r i, X r j) = required k

def PossibleConflict (U : Partial R C) (i j : C) : Prop :=
  ∃ X, Completes U X ∧ Conflict X i j

def Linked (X : Complete R C) : C → C → Prop :=
  Relation.ReflTransGen (Conflict X)

def NontrivialAt (X : Complete R C) (i : C) : Prop :=
  ∃ j, Conflict X i j

def SameWitness (X : Complete R C) (i j : C) (Q : Set R) : Prop :=
  ∃ k : Fin 3, ∀ r, r ∈ Q ↔ (X r i, X r j) = required k

variable [LinearOrder C]

/-- Song's complete, root-known criterion. The common crossover condition is written
as every left endpoint preceding every right endpoint in its component.
Excluding the root removes the 00 pattern class. -/
def SongGood (X : Complete R C) : Prop :=
  ∀ c, NontrivialAt X c →
    (∀ i j u v, Linked X c i → Linked X c u →
      i < j → u < v → Conflict X i j → Conflict X u v → i < v) ∧
    (∃ Q : Set R, Q.Nonempty ∧
      ∀ i j, Linked X c i → i < j → Conflict X i j → SameWitness X i j Q)

noncomputable def gallCount [Fintype C] (X : Complete R C) : ℕ := by
  classical
  exact (Finset.univ.filter fun c =>
    NontrivialAt X c ∧ ∀ i, Linked X c i → c ≤ i).card

def Satisfiable (U : Partial R C) : Prop :=
  ∃ X, Completes U X ∧ SongGood X

def Optimal [Fintype C] (U : Partial R C) (X : Complete R C) : Prop :=
  Completes U X ∧ SongGood X ∧
  ∀ Y, Completes U Y → SongGood Y → gallCount X ≤ gallCount Y

def blockProjection {B : Type*} (U : Partial R C) (block : C → B) (b : B) :
    Partial R {i : C // block i = b} :=
  fun r i => U r i.1

def glued {B : Type*} (block : C → B)
    («local» : ∀ b : B, Complete R {i : C // block i = b}) : Complete R C :=
  fun r i => «local» (block i) r ⟨i, rfl⟩

def rowProjection (U : Partial R C) (K : Finset R) : Partial {r : R // r ∈ K} C :=
  fun r i => U r.1 i

def RowExtension (U : Partial R C) (q p : R) : Prop :=
  ∀ i b, U p i = some b → U q i = some b

def siteProjection (U : Partial R C) (K : Finset C) : Partial R {i : C // i ∈ K} :=
  fun r i => U r i.1

end LocalCompletionsChallenge

open scoped BigOperators

namespace LocalCompletionsChallenge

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

end LocalCompletionsChallenge
