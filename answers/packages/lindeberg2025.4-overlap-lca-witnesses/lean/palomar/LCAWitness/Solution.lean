import LCAWitness.Main

namespace LCAWitnessChallenge

open LCAWitness Finset

section
variable {V : Type*} [Fintype V] [DecidableEq V] [PartialOrder V]

theorem unique_iff_unique_minimal {A : Finset V} {v : V} :
    IsUniqueLCA A v ↔ IsLCA A v ∧ ∀ w, IsLCA A w → w = v := by
  exact LCAWitness.unique_iff_unique_minimal

theorem leaf_witness_iff (unique : Bool) (v : V) (A : Finset V) :
    Witness (cluster v) (obstructions unique v) A ↔ LeafWitness unique v A := by
  exact LCAWitness.leaf_witness_iff unique v A

theorem leaf_witness_bound (unique : Bool) (v : V) {A : Finset V}
    (h : LeafWitness unique v A) :
    ∃ W ⊆ A, LeafWitness unique v W ∧
      W.card ≤ max 2 (overlapNumber (clusters (V := V))) := by
  exact LCAWitness.leaf_witness_bound unique v h

theorem minimal_leaf_witness_bound (unique : Bool) (v : V) {A : Finset V}
    (h : LeafWitness unique v A)
    (hminimal : ∀ a ∈ A, ¬ LeafWitness unique v (A.erase a)) :
    A.card ≤ max 2 (overlapNumber (clusters (V := V))) := by
  exact LCAWitness.minimal_leaf_witness_bound unique v h hminimal

end

section
variable {α : Type*} [DecidableEq α]

theorem private_obstructions {U A : Finset α} {B : Finset (Finset α)}
    (h : MinimalWitness U B A) (hsize : 3 ≤ A.card) :
    ∃ f : {a // a ∈ A} → Finset α,
      (∀ a, f a ∈ B ∧ A.erase a.1 ⊆ f a ∧ a.1 ∉ f a) ∧
      Function.Injective f ∧
      (∀ a b, a ≠ b → Overlap (f a) (f b)) := by
  exact LCAWitness.private_obstructions h hsize

theorem reduced_obstructions_preserve {U A : Finset α} {B : Finset (Finset α)} :
    Witness U (maximalObstructions (B.image (fun D => U ∩ D))) A ↔ Witness U B A := by
  exact LCAWitness.reduced_obstructions_preserve

theorem spectrum_interval {U : Finset α} {B : Finset (Finset α)} {m k : ℕ}
    (hm : MinimumSize U B m) :
    Spectrum U B k ↔ m ≤ k ∧ k ≤ U.card := by
  exact LCAWitness.spectrum_interval hm

theorem common_exact_size {ι : Type*} (U : ι → Finset α)
    (B : ι → Finset (Finset α)) (μ : ι → ℕ)
    (hμ : ∀ i, MinimumSize (U i) (B i) (μ i)) (k : ℕ) :
    (∀ i, Spectrum (U i) (B i) k) ↔
      (∀ i, μ i ≤ k) ∧ (∀ i, k ≤ (U i).card) := by
  exact LCAWitness.common_exact_size U B μ hμ k

end

section
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

theorem minCover_correct (mask : α → Finset ι) (xs : List α) (S : Finset ι) (k : ℕ) :
    AtMost (minCover mask xs S) k ↔
      ∃ ys ∈ selections xs, S ⊆ coverage mask ys ∧ ys.length ≤ k := by
  exact LCAWitness.minCover_correct mask xs S k

theorem minCover_some_spec (mask : α → Finset ι) (xs : List α) (S : Finset ι) (k : ℕ)
    (hk : minCover mask xs S = some k) :
    (∃ ys ∈ selections xs, S ⊆ coverage mask ys ∧ ys.length = k) ∧
      ∀ ys ∈ selections xs, S ⊆ coverage mask ys → k ≤ ys.length := by
  exact LCAWitness.minCover_some_spec mask xs S k hk

theorem minCover_none_iff (mask : α → Finset ι) (xs : List α) (S : Finset ι) :
    minCover mask xs S = none ↔
      ¬ ∃ ys ∈ selections xs, S ⊆ coverage mask ys := by
  exact LCAWitness.minCover_none_iff mask xs S

theorem witness_dp_correct (U : Finset α) (B : Finset (Finset α)) (xs : List α)
    (hx : xs.Nodup) (hxs : xs.toFinset = U) (hB : B.Nonempty) (k : ℕ) :
    AtMost (minCover (obstructionMask B) xs univ) k ↔
      ∃ A, Witness U B A ∧ A.card ≤ k := by
  exact LCAWitness.witness_dp_correct U B xs hx hxs hB k

theorem dp_state_count (m q : ℕ) :
    Fintype.card (Fin (m + 1) × Finset (Fin q)) = (m + 1) * 2 ^ q := by
  exact LCAWitness.dp_state_count m q

end

section
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem sharp_hasse_overlapNumber (h : 3 ≤ Fintype.card α) :
    overlapNumber (clusters (V := {C // C ∈ sharpClusters (univ : Finset α)})) =
      Fintype.card α := by
  exact LCAWitness.sharp_hasse_overlapNumber h

theorem sharp_hasse_witness (h : 3 ≤ Fintype.card α) :
    ∃ (v : {C // C ∈ sharpClusters (univ : Finset α)})
      (W : Finset {C // C ∈ sharpClusters (univ : Finset α)}),
      LeafWitness true v W ∧ W.card = Fintype.card α ∧
      ∀ A, LeafWitness false v A → A = W := by
  exact LCAWitness.sharp_hasse_witness h

end

end LCAWitnessChallenge
