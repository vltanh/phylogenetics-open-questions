module

public import Strata.Results

public section

namespace StrataChallenge

open Strata
open scoped BigOperators

theorem cut_equivalence {n k r : ℕ} (hn : 4 ≤ n) (M : Matrix n k)
    (intersect : IntersectFour M) : Good M r ↔ Triples M r :=
  Strata.cut_equivalence hn M intersect

theorem erasure_equivalence {n k r : ℕ} (M : Matrix n k) :
    Good M r ↔ ∀ erased : Finset (Fin k), erased.card < r →
      ∀ f : Fin n → Fin 4, Function.Surjective f →
        ∃ i, i ∉ erased ∧ Crosses M f i :=
  Strata.erasure_equivalence M

theorem completion_mass_of_histogram {R S X : Type*} [Fintype R] [DecidableEq R] [Fintype X]
    (weight : X → ℝ) (shared other : R → S) (target : S × X → ℕ)
    (same : rowHist shared = rowHist other) :
    eventMass (fun completion : R → X => ∏ i, weight (completion i))
        (fun completion => rowHist (fun i => (shared i, completion i)) = target) =
      eventMass (fun completion : R → X => ∏ i, weight (completion i))
        (fun completion => rowHist (fun i => (other i, completion i)) = target) :=
  Strata.completion_mass_of_histogram weight shared other target same

theorem overlap_identity {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    (shared : S → ℝ) (left : X → ℝ) (right : Y → ℝ)
    (projection : S → Prop) [DecidablePred projection] (matchesLeft : S → X → Prop) (matchesRight : S → Y → Prop)
    (cLeft cRight : ℝ)
    (leftConst : ∀ s, eventMass left (matchesLeft s) = if projection s then cLeft else 0)
    (rightConst : ∀ s, eventMass right (matchesRight s) = if projection s then cRight else 0) :
    overlapMass shared left right matchesLeft matchesRight * eventMass shared projection =
      (∑ s, shared s * eventMass left (matchesLeft s)) *
        (∑ s, shared s * eventMass right (matchesRight s)) :=
  Strata.overlap_identity shared left right projection matchesLeft matchesRight cLeft cRight leftConst rightConst

theorem projected_union_bound {Ω C J : Type*} [Fintype Ω] [Fintype C] [Nonempty J]
    (weight : Ω → ℝ) (positive : ∀ x, 0 ≤ weight x)
    (failure exception : Ω → Prop) (badType : C → Ω → Prop)
    (projection : C → J → Ω → Prop) (bound : C → J → ℝ)
    (cover : ∀ x, failure x → exception x ∨ ∃ t, badType t x)
    (restriction : ∀ t j x, badType t x → projection t j x)
    (massBound : ∀ t j, eventMass weight (projection t j) ≤ bound t j) :
    eventMass weight failure ≤ eventMass weight exception + ∑ t, ⨅ j, bound t j :=
  Strata.projected_union_bound weight positive failure exception badType projection bound cover restriction massBound

end StrataChallenge
