import AnchoredPolymer.Model

namespace AnchoredPolymerChallenge
open AnchoredPolymer

variable {V : Type} [Fintype V] [DecidableEq V]

theorem feasible_iff_no_internal_conflict (R : Rules V) :
    (∃ a, R.legal a) ↔
      ∀ v w, R.atom v w → ¬ (R.strict v w ∨ R.forbidden v w) := by
  sorry

theorem forced_ties_are_atoms (R : Rules V) (h : ∃ a, R.legal a) (v w : V) :
    (∀ a, R.legal a → Tied a v w) ↔ R.atom v w := by
  sorry

theorem singleton_communicate_iff_skeleton
    (rowSuccessor equal : V → V → Prop) (a b : Alignment V)
    (ha : (positiveRules rowSuccessor equal).legal a)
    (hb : (positiveRules rowSuccessor equal).legal b) :
    Relation.ReflTransGen (Step (positiveRules rowSuccessor equal) nativeEdit) a b ↔
      skeleton equal a = skeleton equal b := by
  sorry

theorem atomic_diameter (R : Rules V)
    (withoutEqualities : ∀ v w, ¬ R.equal v w)
    (acyclic : ∀ v, ¬ Relation.TransGen R.precedes v v)
    (a b : Alignment V) (ha : R.legal a) (hb : R.legal b) :
    ∃ n ≤ 2 * Fintype.card V + Nat.choose (Fintype.card V) 2,
      Steps (Step R atomicEdit) n a b := by
  sorry

theorem atomic_degree_bound (R : Rules V) (a : Alignment V)
    (neighbors : Finset (Alignment V)) (h : ∀ b ∈ neighbors, Step R atomicEdit a b) :
    neighbors.card ≤ 2 * Fintype.card V + 2 * (a.length - 1) := by
  sorry

theorem valid_full_suffix_iff_legal (R : Rules V)
    (withoutEqualities : ∀ v w, ¬ R.equal v w) (a : Alignment V) :
    ValidSuffix R ∅ a ↔ R.legal a := by
  sorry

theorem suffixes_correct (R : Rules V) (used : Finset V)
    (fuel : ℕ) (tail : Alignment V) :
    tail ∈ suffixes R fuel used ↔ ValidSuffix R used tail ∧ tail.length ≤ fuel := by
  sorry

theorem count_equals_suffix_card (R : Rules V) (used : Finset V) (fuel : ℕ) :
    count R fuel used = (suffixes R fuel used).card := by
  sorry

theorem projected_energy_automaton (gap isolated : ℤ) (events : List (Option PairEvent)) :
    automatonEnergy gap isolated GapRun.none events =
      directEnergy gap isolated none (events.filterMap id) := by
  sorry

end AnchoredPolymerChallenge
