import Mathlib

open scoped BigOperators
noncomputable section

namespace BoundedARG

abbrev Material (samples sites : ℕ) := Fin sites → Finset (Fin samples)

structure Carrier (Population : Type) (samples sites : ℕ) where
  population : Population
  material : Material samples sites

def CarriesSomething {Population : Type} {samples sites : ℕ}
    (carrier : Carrier Population samples sites) : Prop :=
  ∃ i, (carrier.material i).Nonempty

def Partitioned {Population : Type} {samples sites k : ℕ}
    (state : Fin k → Carrier Population samples sites) : Prop :=
  (∀ i : Fin sites, Pairwise fun a b : Fin k =>
    Disjoint ((state a).material i) ((state b).material i)) ∧
  ∀ (i : Fin sites) (sample : Fin samples), ∃ c, sample ∈ (state c).material i

def merged {Population : Type} {samples sites : ℕ}
    (left right : Carrier Population samples sites) : Carrier Population samples sites :=
  ⟨left.population, fun i => left.material i ∪ right.material i⟩

def leftOf {Population : Type} {samples sites : ℕ}
    (carrier : Carrier Population samples sites) (cut : ℕ) : Carrier Population samples sites :=
  ⟨carrier.population, fun i => if i.val < cut then carrier.material i else ∅⟩

def rightOf {Population : Type} {samples sites : ℕ}
    (carrier : Carrier Population samples sites) (cut : ℕ) : Carrier Population samples sites :=
  ⟨carrier.population, fun i => if cut ≤ i.val then carrier.material i else ∅⟩

def moved {Population : Type} {samples sites : ℕ}
    (carrier : Carrier Population samples sites) (target : Population) :
    Carrier Population samples sites :=
  ⟨target, carrier.material⟩

def occupancy {Population : Type} [DecidableEq Population] {samples sites k : ℕ}
    (state : Fin k → Carrier Population samples sites) (p : Population) : ℕ :=
  (Finset.univ.filter fun j => (state j).population = p).card

def passesDaughterBound {Population : Type} [DecidableEq Population] {samples sites k : ℕ}
    (state : Fin k → Carrier Population samples sites) (p : Population) : Prop :=
  occupancy state p ≤ 1

def coherent {samples sites : ℕ} (material : Material samples sites) : Prop :=
  ∀ i j, material i = material j

def firstAcceptedBy (attempts : ℕ) (acceptance joint : ℝ) : ℝ :=
  ∑ j ∈ Finset.range attempts, (1 - acceptance) ^ j * joint

/-- Positive probability per time window of reaching an absorbing set. -/
def survivalBound (epsilon : ℝ) (windows : ℕ) : ℝ :=
  (1 - epsilon) ^ windows

theorem active_carrier_cap {Population : Type} {samples sites k : ℕ}
    (state : Fin k → Carrier Population samples sites)
    (hPartition : Partitioned state) (hNonempty : ∀ a, CarriesSomething (state a)) :
    k ≤ samples * sites := by
  sorry

theorem crossover_preserves_material {Population : Type} {samples sites : ℕ}
    (carrier : Carrier Population samples sites) (cut : ℕ) (i : Fin sites) :
    Disjoint ((leftOf carrier cut).material i) ((rightOf carrier cut).material i) ∧
      (leftOf carrier cut).material i ∪ (rightOf carrier cut).material i = carrier.material i := by
  sorry

theorem zero_crossover_coherence {Population : Type} {samples sites : ℕ}
    (left right : Carrier Population samples sites) (target : Population)
    (hLeft : coherent left.material) (hRight : coherent right.material) :
    coherent (merged left right).material ∧ coherent (moved left target).material := by
  sorry

theorem capped_conditional_law (attempts : ℕ) (acceptance joint : ℝ)
    (ha : 0 < acceptance) (ha1 : acceptance ≤ 1) (hj : 0 ≤ joint ∧ joint ≤ acceptance) :
    firstAcceptedBy attempts acceptance joint =
      (1 - (1 - acceptance) ^ attempts) * (joint / acceptance) := by
  sorry

theorem survival_vanishes (epsilon : ℝ) (h : 0 < epsilon ∧ epsilon ≤ 1) :
    Filter.Tendsto (survivalBound epsilon) Filter.atTop (nhds 0) := by
  sorry

theorem zero_migration_daughter_condition {Population : Type} [DecidableEq Population]
    {samples sites k : ℕ} (state : Fin k → Carrier Population samples sites)
    (branch : Population) (hRepresented : 0 < occupancy state branch) :
    passesDaughterBound state branch ↔ occupancy state branch = 1 := by
  sorry

end BoundedARG
