import Mathlib

namespace AnchoredPolymer
open scoped BigOperators

abbrev Alignment (V : Type) := List (Finset V)

variable {V : Type} [DecidableEq V]

def Occupies (a : Alignment V) (i : Fin a.length) (v : V) : Prop :=
  v ∈ a.get i

def WellFormed (a : Alignment V) : Prop :=
  (∀ column ∈ a, column.Nonempty) ∧ ∀ v, ∃! i : Fin a.length, Occupies a i v

def Separated (a : Alignment V) (v w : V) : Prop :=
  ∀ i, Occupies a i v → ¬ Occupies a i w

def Tied (a : Alignment V) (v w : V) : Prop :=
  ∃ i, Occupies a i v ∧ Occupies a i w

def Ordered (rel : ℕ → ℕ → Prop) (a : Alignment V) (v w : V) : Prop :=
  ∃ i j : Fin a.length, Occupies a i v ∧ Occupies a j w ∧ rel i.val j.val

structure Rules (V : Type) where
  strict : V → V → Prop
  weak : V → V → Prop
  equal : V → V → Prop
  forbidden : V → V → Prop

def Rules.precedes (R : Rules V) (v w : V) : Prop :=
  R.strict v w ∨ R.weak v w ∨ R.equal v w ∨ R.equal w v

def Rules.legal (R : Rules V) (a : Alignment V) : Prop :=
  WellFormed a ∧
    (∀ v w, R.strict v w → Ordered (· < ·) a v w) ∧
    (∀ v w, R.weak v w → Ordered (· ≤ ·) a v w) ∧
    (∀ v w, R.equal v w → Tied a v w) ∧
    (∀ v w, R.forbidden v w → Separated a v w)

def Rules.atom (R : Rules V) (v w : V) : Prop :=
  Relation.ReflTransGen R.precedes v w ∧ Relation.ReflTransGen R.precedes w v

def positiveRules (rowSuccessor equal : V → V → Prop) : Rules V :=
  ⟨rowSuccessor, fun _ _ => False, equal, fun _ _ => False⟩

def Anchored (equal : V → V → Prop) (v : V) : Prop :=
  ∃ w, w ≠ v ∧ Relation.ReflTransGen (fun x y => equal x y ∨ equal y x) v w

noncomputable def skeleton (equal : V → V → Prop) (a : Alignment V) : Alignment V := by
  classical
  exact (a.map (Finset.filter (Anchored equal))).filter (fun c => decide c.Nonempty)

def splitMerge (one two : Alignment V) : Prop :=
  ∃ c d : Finset V, c.Nonempty ∧ d.Nonempty ∧ Disjoint c d ∧
    (c.card = 1 ∨ d.card = 1) ∧ one = [c ∪ d] ∧ two = [c, d]

def singleSlide (before after : Alignment V) : Prop :=
  ∃ (c d : Finset V) (v : V), Disjoint c d ∧ d.Nonempty ∧
    v ∈ c ∧ (c.erase v).Nonempty ∧ before = [c, d] ∧ after = [c.erase v, insert v d]

def exchange (before after : Alignment V) : Prop :=
  ∃ c d : Finset V, c.Nonempty ∧ d.Nonempty ∧ Disjoint c d ∧
    before = [c, d] ∧ after = [d, c]

def nativeEdit (a b : Alignment V) : Prop :=
  splitMerge a b ∨ splitMerge b a ∨ singleSlide a b ∨ singleSlide b a ∨
    singleSlide a.reverse b.reverse ∨ singleSlide b.reverse a.reverse

def atomicEdit (a b : Alignment V) : Prop :=
  splitMerge a b ∨ splitMerge b a ∨ exchange a b

def Step (R : Rules V) (edit : Alignment V → Alignment V → Prop)
    (a b : Alignment V) : Prop :=
  R.legal a ∧ R.legal b ∧ ∃ p q x y : Alignment V,
    a = p ++ x ++ q ∧ b = p ++ y ++ q ∧ edit x y

inductive Steps (edge : Alignment V → Alignment V → Prop) :
    ℕ → Alignment V → Alignment V → Prop
  | refl (a : Alignment V) : Steps edge 0 a a
  | tail {n : ℕ} {a b c : Alignment V} :
      Steps edge n a b → edge b c → Steps edge (n+1) a c

def Next (R : Rules V) (used column : Finset V) : Prop :=
  column.Nonempty ∧ Disjoint used column ∧
    (∀ v w, w ∈ column → R.strict v w → v ∈ used) ∧
    (∀ v w, w ∈ column → R.weak v w → v ∈ used ∪ column) ∧
    (∀ v w, R.forbidden v w → ¬ (v ∈ column ∧ w ∈ column))

def Ideal (R : Rules V) (used : Finset V) : Prop :=
  ∀ v w, w ∈ used → R.precedes v w → v ∈ used

variable [Fintype V]

noncomputable def choices (R : Rules V) (used : Finset V) : Finset (Finset V) := by
  classical
  exact (Finset.univ \ used).powerset.filter (Next R used)

def ValidSuffix (R : Rules V) : Finset V → Alignment V → Prop
  | used, [] => used = Finset.univ
  | used, c :: rest => Next R used c ∧ ValidSuffix R (used ∪ c) rest

noncomputable def suffixes (R : Rules V) : ℕ → Finset V → Finset (Alignment V)
  | 0, used => if used = Finset.univ then {[]} else ∅
  | fuel + 1, used =>
      if used = Finset.univ then {[]} else
        (choices R used).biUnion
          (fun c => (suffixes R fuel (used ∪ c)).image (List.cons c))

noncomputable def count (R : Rules V) : ℕ → Finset V → ℕ
  | 0, used => if used = Finset.univ then 1 else 0
  | fuel + 1, used =>
      if used = Finset.univ then 1 else
        ∑ c ∈ choices R used, count R fuel (used ∪ c)

inductive PairEvent
  | substitution (cost : ℤ)
  | gap (row : Bool)
  deriving DecidableEq

inductive GapRun
  | none
  | one (row : Bool)
  | long (row : Bool)

def closeRun (isolated : ℤ) : GapRun → ℤ
  | .one _ => isolated
  | _ => 0

def advance (gap isolated : ℤ) (run : GapRun) : Option PairEvent → ℤ × GapRun
  | none => (0, run)
  | some (.substitution c) => (c + closeRun isolated run, .none)
  | some (.gap row) =>
      match run with
      | .none => (gap, .one row)
      | .one old =>
          if old = row then (gap, .long row) else (gap + isolated, .one row)
      | .long old =>
          if old = row then (gap, .long row) else (gap, .one row)

def automatonEnergy (gap isolated : ℤ) : GapRun → List (Option PairEvent) → ℤ
  | run, [] => closeRun isolated run
  | run, event :: events =>
      let result := advance gap isolated run event
      result.1 + automatonEnergy gap isolated result.2 events

def directEnergy (gap isolated : ℤ) : Option PairEvent → List PairEvent → ℤ
  | _, [] => 0
  | _, .substitution c :: events =>
      c + directEnergy gap isolated (some (.substitution c)) events
  | prev, .gap row :: events =>
      let current := some (.gap row)
      gap + (if current = prev ∨ current = events.head? then 0 else isolated) +
        directEnergy gap isolated current events

end AnchoredPolymer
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
