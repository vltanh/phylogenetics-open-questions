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
  classical
  choose site sampled using hNonempty
  choose sample membership using sampled
  let witness : Fin k → Fin samples × Fin sites := fun a => (sample a, site a)
  have injective : Function.Injective witness := by
    intro a b h
    by_contra hne
    have hi : site a = site b := congrArg Prod.snd h
    have hs : sample a = sample b := congrArg Prod.fst h
    have hd := hPartition.1 (site a) hne
    have hb := membership b
    rw [← hi, ← hs] at hb
    exact Finset.disjoint_left.mp hd (membership a) hb
  simpa using Fintype.card_le_of_injective witness injective

theorem crossover_preserves_material {Population : Type} {samples sites : ℕ}
    (carrier : Carrier Population samples sites) (cut : ℕ) (i : Fin sites) :
    Disjoint ((leftOf carrier cut).material i) ((rightOf carrier cut).material i) ∧
      (leftOf carrier cut).material i ∪ (rightOf carrier cut).material i = carrier.material i := by
  by_cases h : i.val < cut
  · simp [leftOf, rightOf, h, Nat.not_le.mpr h]
  · simp [leftOf, rightOf, h, Nat.le_of_not_lt h]

theorem zero_crossover_coherence {Population : Type} {samples sites : ℕ}
    (left right : Carrier Population samples sites) (target : Population)
    (hLeft : coherent left.material) (hRight : coherent right.material) :
    coherent (merged left right).material ∧ coherent (moved left target).material := by
  unfold coherent at *
  exact ⟨fun i j => by simp only [merged, hLeft i j, hRight i j],
    fun i j => hLeft i j⟩

theorem capped_conditional_law (attempts : ℕ) (acceptance joint : ℝ)
    (ha : 0 < acceptance) (_ha1 : acceptance ≤ 1) (_hj : 0 ≤ joint ∧ joint ≤ acceptance) :
    firstAcceptedBy attempts acceptance joint =
      (1 - (1 - acceptance) ^ attempts) * (joint / acceptance) := by
  induction attempts with
  | zero => simp [firstAcceptedBy]
  | succ n ih =>
    rw [firstAcceptedBy, Finset.sum_range_succ, ← firstAcceptedBy, ih, pow_succ]
    field_simp [ne_of_gt ha]
    ring

theorem survival_vanishes (epsilon : ℝ) (h : 0 < epsilon ∧ epsilon ≤ 1) :
    Filter.Tendsto (survivalBound epsilon) Filter.atTop (nhds 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
  rw [abs_of_nonneg (by linarith [h.2] : 0 ≤ 1 - epsilon)]
  linarith [h.1]

theorem zero_migration_daughter_condition {Population : Type} [DecidableEq Population]
    {samples sites k : ℕ} (state : Fin k → Carrier Population samples sites)
    (branch : Population) (hRepresented : 0 < occupancy state branch) :
    passesDaughterBound state branch ↔ occupancy state branch = 1 := by
  unfold passesDaughterBound
  omega

end BoundedARG
