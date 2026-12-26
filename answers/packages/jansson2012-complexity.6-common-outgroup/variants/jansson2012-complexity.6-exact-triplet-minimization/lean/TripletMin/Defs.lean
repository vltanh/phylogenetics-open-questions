import PartitionIE.Defs

open scoped BigOperators

namespace TripletMin
noncomputable section
attribute [local instance] Classical.propDecidable

-- BEGIN TRIPLET DEFINITIONS
def ComponentPartition {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) : Prop :=
  (∀ i, (blocks i).Nonempty) ∧
    (∀ i, blocks i ⊆ S) ∧
    (Pairwise fun i j => Disjoint (blocks i) (blocks j)) ∧
    PartitionIE.mergeBlocks blocks Finset.univ = S

def childCost {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (B : Finset (Fin c)) : ℕ :=
  opt (PartitionIE.mergeBlocks blocks B) +
    (PartitionIE.mergeBlocks blocks B).card.choose 2 *
      (S.card - (PartitionIE.mergeBlocks blocks B).card)

def joinScore {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (p : PartitionIE.Plan c r) : ℕ :=
  (∑ i, opt (PartitionIE.mergeBlocks blocks (p i))) +
    ∑ i, (PartitionIE.mergeBlocks blocks (p i)).card.choose 2 *
      (S.card - (PartitionIE.mergeBlocks blocks (p i)).card)

def localFamilies {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) : PartitionIE.Families c r :=
  fun _ => PartitionIE.permittedBlocks S blocks

def localWeights {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ) :
    PartitionIE.Weights c r := fun _ => childCost S blocks opt

def localPolynomial {α : Type*} [DecidableEq α] {c r : ℕ}
    (cap : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) : Polynomial ℤ :=
  PartitionIE.signedPolynomial cap (localFamilies (r := r) S blocks)
    (localWeights S blocks opt)

def stepCosts {α : Type*} [DecidableEq α] {c r : ℕ}
    (cap : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) : Finset ℕ :=
  (Finset.range (cap + 1)).filter fun q =>
    ∃ p : PartitionIE.Plan c r,
      PartitionIE.Allowed (localFamilies S blocks) p ∧
        PartitionIE.ExactPartition p ∧ joinScore S blocks opt p = q

/-- An unordered partition of the component indices into nonempty blocks. -/
def UnorderedPartition {c : ℕ} (Q : Finset (Finset (Fin c))) : Prop :=
  (∀ B ∈ Q, B.Nonempty) ∧
    (Q : Set (Finset (Fin c))).PairwiseDisjoint id ∧
    Q.biUnion id = Finset.univ

/-- Delete the padding slots and forget the order. -/
def planBlocks {c r : ℕ} (p : PartitionIE.Plan c r) : Finset (Finset (Fin c)) :=
  (Finset.univ.filter fun i => (p i).Nonempty).image p
-- END TRIPLET DEFINITIONS

end
end TripletMin
