module

public import LocalCompletions.Main

set_option autoImplicit false

@[expose] public section

namespace LocalCompletionsChallenge

variable {R C : Type*}

/-- The possible edge test uses a system of distinct row representatives. -/
theorem matching_characterizes_possible_conflict
    [Fintype R] [DecidableEq R] [Fintype C] [LinearOrder C]
    (U : Partial R C) (i j : C) (hne : i ≠ j) :
    PossibleConflict U i j ↔
      ∃ witness : Fin 3 → R, Function.Injective witness ∧
        ∀ k, Allows (U (witness k) i) (required k).1 ∧
          Allows (U (witness k) j) (required k).2 := by
  exact LocalCompletions.matching_characterizes_possible_conflict U i j hne

/-- A partition cutting no possible edge splits feasibility into independent blocks. -/
theorem feasible_by_blocks
    [Fintype R] [DecidableEq R] [Fintype C] [LinearOrder C] {B : Type*} (U : Partial R C) (block : C → B)
    (hblock : ∀ i j, PossibleConflict U i j → block i = block j) :
    Satisfiable U ↔ ∀ b, Satisfiable (blockProjection U block b) := by
  exact LocalCompletions.feasible_by_blocks U block hblock

/-- Gluing optimal local completions gives a global optimum and adds their costs. -/
theorem optimum_by_blocks
    [Fintype R] [DecidableEq R] [Fintype C] [LinearOrder C] {B : Type*} [Fintype B] [DecidableEq B]
    (U : Partial R C) (block : C → B)
    (hblock : ∀ i j, PossibleConflict U i j → block i = block j)
    («local» : ∀ b : B, Complete R {i : C // block i = b})
    (hlocal : ∀ b, Optimal (blockProjection U block b) («local» b)) :
    Optimal U (glued block «local») ∧
      gallCount (glued block «local») = ∑ b, gallCount («local» b) := by
  exact LocalCompletions.optimum_by_blocks U block hblock «local» hlocal

/-- A row core may keep one representative per maximal observed partial type. -/
theorem feasible_by_row_core
    [Fintype R] [DecidableEq R] [Fintype C] [LinearOrder C] (U : Partial R C) (K : Finset R)
    (rep : R → {r : R // r ∈ K}) (hrep : ∀ r, RowExtension U (rep r).1 r) :
    Satisfiable U ↔ Satisfiable (rowProjection U K) := by
  exact LocalCompletions.feasible_by_row_core U K rep hrep

/-- Giving omitted rows their representative's completed pattern retains the minimum cost.
The representative map fixes all retained row positions. -/
theorem optimum_by_row_core
    [Fintype R] [DecidableEq R] [Fintype C] [LinearOrder C] (U : Partial R C) (K : Finset R)
    (rep : R → {r : R // r ∈ K}) (hrep : ∀ r, RowExtension U (rep r).1 r)
    (hfix : ∀ r : {r : R // r ∈ K}, rep r.1 = r)
    (X : Complete {r : R // r ∈ K} C) (hX : Optimal (rowProjection U K) X) :
    Optimal U (fun r i => X (rep r) i) ∧
      gallCount (fun r i => X (rep r) i) = gallCount X := by
  exact LocalCompletions.optimum_by_row_core U K rep hrep hfix X hX

/-- A monotone retraction collapses only adjacent runs. The observations must agree
at every original position and its representative. -/
theorem feasible_by_site_runs
    [Fintype R] [DecidableEq R] [Fintype C] [LinearOrder C] (U : Partial R C) (K : Finset C)
    (rep : C → {i : C // i ∈ K})
    (hfix : ∀ i : {i : C // i ∈ K}, rep i.1 = i)
    (hmono : Monotone (fun i => (rep i).1))
    (hobs : ∀ r i, U r (rep i).1 = U r i) :
    Satisfiable U ↔ Satisfiable (siteProjection U K) := by
  exact LocalCompletions.feasible_by_site_runs U K rep hfix hmono hobs

/-- An optimal compressed completion expands to an optimum in the original order. -/
theorem optimum_by_site_runs
    [Fintype R] [DecidableEq R] [Fintype C] [LinearOrder C] (U : Partial R C) (K : Finset C)
    (rep : C → {i : C // i ∈ K})
    (hfix : ∀ i : {i : C // i ∈ K}, rep i.1 = i)
    (hmono : Monotone (fun i => (rep i).1))
    (hobs : ∀ r i, U r (rep i).1 = U r i)
    (X : Complete R {i : C // i ∈ K}) (hX : Optimal (siteProjection U K) X) :
    Optimal U (fun r i => X r (rep i)) ∧
      gallCount (fun r i => X r (rep i)) = gallCount X := by
  exact LocalCompletions.optimum_by_site_runs U K rep hfix hmono hobs X hX

end LocalCompletionsChallenge

namespace LocalCompletionsChallenge

variable {R C T D V : Type*}

theorem projection_bound
    [LinearOrder C] [LinearOrder D] [Fintype C] [Fintype D] {X : Complete R C} (h : SongGood X) (f : T → R)
    (g : D → C) (hg : Monotone g) :
    SongGood (pull X f g) ∧ gallCount (pull X f g) ≤ gallCount X := by
  exact LocalCompletions.projection_bound h f g hg

theorem dominated_runs
    [LinearOrder C] [Fintype C] (U : Partial R C) (K : Finset C)
    (g : C → {i : C // i ∈ K}) (hg : Monotone g)
    (obs : ∀ r i b, U r i = some b → U r (g i).val = some b) :
    (Satisfiable U ↔ Satisfiable (siteProjection U K)) ∧
    ∀ X, Optimal (siteProjection U K) X →
      Optimal U (fun r i => X r (g i)) ∧ gallCount (fun r i => X r (g i)) = gallCount X := by
  exact LocalCompletions.dominated_runs U K g hg obs

theorem fill_unique (U : Partial R C) (X : Complete R C) :
    Completes U X ↔ ∃! a, X = fill U a := by
  exact LocalCompletions.fill_unique U X

theorem search_size [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] (U : Partial R C) :
    Fintype.card (Hole U → Bool) = 2 ^ Fintype.card (Hole U) := by
  exact LocalCompletions.search_size U

theorem best_fill
    [LinearOrder C] [Fintype C] (U : Partial R C) :
    Satisfiable U ↔ ∃ a, Optimal U (fill U a) := by
  exact LocalCompletions.best_fill U

theorem ranking [Fintype V] (G : V → V → Prop) :
    TwoAcyclic G ↔ ∃ c r, Increases G c r := by
  exact LocalCompletions.ranking G

theorem star_fills
    [LinearOrder V] {G : V → V → Prop} [DecidableRel G] {c : V → Bool} {r : V → ℕ} (inc : Increases G c r) :
    Completes (starMatrix G) (realize c r) := by
  exact LocalCompletions.star_fills inc

theorem star_good
    [LinearOrder V] [Nonempty V] (c : V → Bool) (r : V → ℕ) :
    SongGood (realize c r) := by
  exact LocalCompletions.star_good c r

theorem star_equivalence
    [LinearOrder V] [Nonempty V] [Fintype V] (G : V → V → Prop) [DecidableRel G] (irr : ∀ x, ¬G x x) :
    (TwoAcyclic G ↔ Satisfiable (starMatrix G)) ∧ (FreeRoot (starMatrix G) ↔ TwoAcyclic G) := by
  exact LocalCompletions.star_equivalence G irr

theorem forced_cost
    [LinearOrder V] [Nonempty V] [Fintype (WithTop V)] (G : V → V → Prop) [DecidableRel G]
    (X : Complete (StarRow V) (WithTop V)) (h : Completes (starMatrix G) X)
    (z : WithTop V → Bool) : gallCount X = 1 ∧ gallCount (orient X z) = 1 := by
  exact LocalCompletions.forced_cost G X h z

end LocalCompletionsChallenge
