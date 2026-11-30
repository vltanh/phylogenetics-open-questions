import Mathlib

/-!
Canonical definitions only.  This file contains no theorem declarations.
Vertices are ordered by descendant <= ancestor, exactly the reachability
partial order of a finite DAG.  Leaves are the minimal vertices of this order.
-/

namespace LCAWitness

open Finset

section Sets
variable {α : Type*} [DecidableEq α]

def Overlap (C D : Finset α) : Prop :=
  (C ∩ D).Nonempty ∧ ¬ C ⊆ D ∧ ¬ D ⊆ C

def PairwiseOverlap (F : Finset (Finset α)) : Prop :=
  ∀ C ∈ F, ∀ D ∈ F, C ≠ D → Overlap C D

noncomputable def overlapNumber (F : Finset (Finset α)) : ℕ := by
  classical
  exact (F.powerset.filter PairwiseOverlap).sup Finset.card

/-- A nonempty set in U that is contained in none of the forbidden clusters. -/
def Witness (U : Finset α) (B : Finset (Finset α)) (A : Finset α) : Prop :=
  A.Nonempty ∧ A ⊆ U ∧ ∀ D ∈ B, ¬ A ⊆ D

def MinimalWitness (U : Finset α) (B : Finset (Finset α)) (A : Finset α) : Prop :=
  Witness U B A ∧ ∀ a ∈ A, ¬ Witness U B (A.erase a)

def Spectrum (U : Finset α) (B : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ A, Witness U B A ∧ A.card = k

def MinimumSize (U : Finset α) (B : Finset (Finset α)) (m : ℕ) : Prop :=
  Spectrum U B m ∧ ∀ k, Spectrum U B k → m ≤ k

noncomputable def maximalObstructions (B : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact B.filter (fun D => ∀ E ∈ B, D ⊆ E → E = D)

def coSingletons (U : Finset α) : Finset (Finset α) :=
  U.image (fun x => U.erase x)

def sharpClusters (U : Finset α) : Finset (Finset α) :=
  insert U (coSingletons U ∪ U.image (fun x => ({x} : Finset α)))

/-- Cluster semantics of the root in the Hasse DAG of a clustering system. -/
def RootLCA (U : Finset α) (F : Finset (Finset α)) (A : Finset α) : Prop :=
  A.Nonempty ∧ A ⊆ U ∧ ∀ C ∈ F, A ⊆ C → C = U

end Sets

section Posets
variable {V : Type*} [Fintype V] [DecidableEq V] [PartialOrder V]

def IsLeaf (v : V) : Prop := ∀ w, w ≤ v → w = v

noncomputable def cluster (v : V) : Finset V := by
  classical
  exact univ.filter (fun x => IsLeaf x ∧ x ≤ v)

noncomputable def clusters : Finset (Finset V) := by
  classical
  exact univ.image (cluster (V := V))

def CommonAncestor (A : Finset V) (v : V) : Prop := ∀ a ∈ A, a ≤ v

def IsLCA (A : Finset V) (v : V) : Prop :=
  CommonAncestor A v ∧ ∀ w, CommonAncestor A w → w ≤ v → v ≤ w

/-- In a finite poset this is equivalent to being the unique minimal common
ancestor; that equivalence is proved, not assumed, in Posets.lean. -/
def IsUniqueLCA (A : Finset V) (v : V) : Prop :=
  CommonAncestor A v ∧ ∀ w, CommonAncestor A w → v ≤ w

noncomputable def lcaObstructions (v : V) : Finset (Finset V) := by
  classical
  exact (univ.filter (fun w => w < v)).image cluster

noncomputable def uniqueObstructions (v : V) : Finset (Finset V) := by
  classical
  exact (univ.filter (fun w => ¬ v ≤ w)).image cluster

def LeafWitness (unique : Bool) (v : V) (A : Finset V) : Prop :=
  A.Nonempty ∧ (∀ a ∈ A, IsLeaf a) ∧
    if unique then IsUniqueLCA A v else IsLCA A v

noncomputable def obstructions (unique : Bool) (v : V) : Finset (Finset V) :=
  if unique then uniqueObstructions v else lcaObstructions v

end Posets

section DynamicProgram
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

def minOption : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def AtMost (a : Option ℕ) (k : ℕ) : Prop := ∃ n, a = some n ∧ n ≤ k

/-- A specification by all subsequences, independent of the optimization DP. -/
def selections : List α → Finset (List α)
  | [] => {[]}
  | x :: xs => selections xs ∪ (selections xs).image (List.cons x)

def coverage (mask : α → Finset ι) : List α → Finset ι
  | [] => ∅
  | x :: xs => mask x ∪ coverage mask xs

/-- No memoization is claimed for this direct Lean evaluator.  The Python
implementation evaluates these (position, uncovered-mask) states with a cache. -/
def minCover (mask : α → Finset ι) : List α → Finset ι → Option ℕ
  | [], S => if S = ∅ then some 0 else none
  | x :: xs, S => minOption (minCover mask xs S)
      ((minCover mask xs (S \ mask x)).map (fun n => n + 1))

def obstructionMask (B : Finset (Finset α)) (x : α) : Finset {D // D ∈ B} :=
  univ.filter (fun D => x ∉ D.1)

end DynamicProgram

end LCAWitness

namespace LCAWitnessChallenge

open LCAWitness Finset

section
variable {V : Type*} [Fintype V] [DecidableEq V] [PartialOrder V]

theorem unique_iff_unique_minimal {A : Finset V} {v : V} :
    IsUniqueLCA A v ↔ IsLCA A v ∧ ∀ w, IsLCA A w → w = v := by
  sorry

theorem leaf_witness_iff (unique : Bool) (v : V) (A : Finset V) :
    Witness (cluster v) (obstructions unique v) A ↔ LeafWitness unique v A := by
  sorry

theorem leaf_witness_bound (unique : Bool) (v : V) {A : Finset V}
    (h : LeafWitness unique v A) :
    ∃ W ⊆ A, LeafWitness unique v W ∧
      W.card ≤ max 2 (overlapNumber (clusters (V := V))) := by
  sorry

theorem minimal_leaf_witness_bound (unique : Bool) (v : V) {A : Finset V}
    (h : LeafWitness unique v A)
    (hminimal : ∀ a ∈ A, ¬ LeafWitness unique v (A.erase a)) :
    A.card ≤ max 2 (overlapNumber (clusters (V := V))) := by
  sorry

end

section
variable {α : Type*} [DecidableEq α]

theorem private_obstructions {U A : Finset α} {B : Finset (Finset α)}
    (h : MinimalWitness U B A) (hsize : 3 ≤ A.card) :
    ∃ f : {a // a ∈ A} → Finset α,
      (∀ a, f a ∈ B ∧ A.erase a.1 ⊆ f a ∧ a.1 ∉ f a) ∧
      Function.Injective f ∧
      (∀ a b, a ≠ b → Overlap (f a) (f b)) := by
  sorry

theorem reduced_obstructions_preserve {U A : Finset α} {B : Finset (Finset α)} :
    Witness U (maximalObstructions (B.image (fun D => U ∩ D))) A ↔ Witness U B A := by
  sorry

theorem spectrum_interval {U : Finset α} {B : Finset (Finset α)} {m k : ℕ}
    (hm : MinimumSize U B m) :
    Spectrum U B k ↔ m ≤ k ∧ k ≤ U.card := by
  sorry

theorem common_exact_size {ι : Type*} (U : ι → Finset α)
    (B : ι → Finset (Finset α)) (μ : ι → ℕ)
    (hμ : ∀ i, MinimumSize (U i) (B i) (μ i)) (k : ℕ) :
    (∀ i, Spectrum (U i) (B i) k) ↔
      (∀ i, μ i ≤ k) ∧ (∀ i, k ≤ (U i).card) := by
  sorry

end

section
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

theorem minCover_correct (mask : α → Finset ι) (xs : List α) (S : Finset ι) (k : ℕ) :
    AtMost (minCover mask xs S) k ↔
      ∃ ys ∈ selections xs, S ⊆ coverage mask ys ∧ ys.length ≤ k := by
  sorry

theorem minCover_some_spec (mask : α → Finset ι) (xs : List α) (S : Finset ι) (k : ℕ)
    (hk : minCover mask xs S = some k) :
    (∃ ys ∈ selections xs, S ⊆ coverage mask ys ∧ ys.length = k) ∧
      ∀ ys ∈ selections xs, S ⊆ coverage mask ys → k ≤ ys.length := by
  sorry

theorem minCover_none_iff (mask : α → Finset ι) (xs : List α) (S : Finset ι) :
    minCover mask xs S = none ↔
      ¬ ∃ ys ∈ selections xs, S ⊆ coverage mask ys := by
  sorry

theorem witness_dp_correct (U : Finset α) (B : Finset (Finset α)) (xs : List α)
    (hx : xs.Nodup) (hxs : xs.toFinset = U) (hB : B.Nonempty) (k : ℕ) :
    AtMost (minCover (obstructionMask B) xs univ) k ↔
      ∃ A, Witness U B A ∧ A.card ≤ k := by
  sorry

theorem dp_state_count (m q : ℕ) :
    Fintype.card (Fin (m + 1) × Finset (Fin q)) = (m + 1) * 2 ^ q := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem sharp_hasse_overlapNumber (h : 3 ≤ Fintype.card α) :
    overlapNumber (clusters (V := {C // C ∈ sharpClusters (univ : Finset α)})) =
      Fintype.card α := by
  sorry

theorem sharp_hasse_witness (h : 3 ≤ Fintype.card α) :
    ∃ (v : {C // C ∈ sharpClusters (univ : Finset α)})
      (W : Finset {C // C ∈ sharpClusters (univ : Finset α)}),
      LeafWitness true v W ∧ W.card = Fintype.card α ∧
      ∀ A, LeafWitness false v A → A = W := by
  sorry

end

end LCAWitnessChallenge
