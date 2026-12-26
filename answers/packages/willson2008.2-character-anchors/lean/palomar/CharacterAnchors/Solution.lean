import CharacterAnchors.Defs

set_option autoImplicit false

open scoped BigOperators

namespace CharacterAnchorsChallenge

open CharacterAnchors

theorem privateAtLeaf {n : ℕ} {N : Network n} {x : Fin n} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : x ∈ N.observed) :
    support N i = {x} ↔ Leaf N x ∧ i ∈ N.origin x := by
  sorry

theorem pairsAnchor {n : ℕ} {N : Network n} {x a : Fin n} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hh : Hybrid N x)
    (hne : x ≠ a) (hs : support N i = {x, a}) :
    ∃ u, i ∈ N.origin u ∧ Arc N u x ∧ NormalPath N u a := by
  sorry

theorem sampledAnchor {n : ℕ} {N : Network n} {x a : Fin n} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hh : Hybrid N x)
    (hp : Parents N x ⊆ N.observed) (hne : x ≠ a) (hs : support N i = {x, a}) :
    Arc N a x := by
  sorry

theorem soleCarrierForces {n : ℕ} {N : Network n} {x p : Fin n}
    {Y : Finset (Fin n)} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hpool : ParentPool N x Y)
    (hc : SoleCarrier N x Y p i) :
    Arc N p x := by
  sorry

theorem twoSoleCarriers {n : ℕ} {N : Network n} {x p q : Fin n}
    {Y : Finset (Fin n)} {i j : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hpool : ParentPool N x Y)
    (hk : AtMostTwo N) (hne : p ≠ q)
    (hp : SoleCarrier N x Y p i) (hq : SoleCarrier N x Y q j) :
    Hybrid N x ∧ Parents N x = {p, q} := by
  sorry

theorem singleAttachment {n : ℕ} {B : Network n} {p : Fin n} {G : Genome}
    (hb : SimpleHomoplasy B) (hpos : PositiveNormals B) (hk : AtMostTwo B)
    (hp : p ∈ B.observed) :
    CanAttach B G {p} ↔ (newOrigin B G).Nonempty ∧
      B.mutated p = G \ newOrigin B G := by
  sorry

theorem pairAttachment {n : ℕ} {B : Network n} {p q : Fin n} {G : Genome}
    (hb : SimpleHomoplasy B) (hpos : PositiveNormals B) (hk : AtMostTwo B)
    (hp : p ∈ B.observed) (hq : q ∈ B.observed) (hne : p ≠ q) :
    CanAttach B G {p, q} ↔
      G \ newOrigin B G ⊆ B.mutated p ∪ B.mutated q ∧
      B.origin p ∪ B.origin q ⊆ G ∧ ¬ Anc B p q ∧ ¬ Anc B q p := by
  sorry

theorem hiddenParentAmbiguity :
    ∃ N₁ N₂ : Network 8, ∃ x p q u : Fin 8, ∃ i j : ℕ,
      SimpleHomoplasy N₁ ∧ SimpleHomoplasy N₂ ∧
      PositiveNormals N₁ ∧ PositiveNormals N₂ ∧
      AtMostTwo N₁ ∧ AtMostTwo N₂ ∧
      SeparatedParents N₁ ∧ SeparatedParents N₂ ∧
      ParentalLoss N₁ ∧ ParentalLoss N₂ ∧ Temporal N₁ ∧ Temporal N₂ ∧
      N₁.observed = N₂.observed ∧ u ∉ N₁.observed ∧
      (∀ v ∈ N₁.observed, N₁.mutated v = N₂.mutated v) ∧
      Leaf N₁ x ∧ Leaf N₂ x ∧
      support N₁ i = {x, p} ∧ support N₁ j = {x, q} ∧
      Parents N₁ x = {p, q} ∧ Parents N₂ x = {u, q} ∧ p ≠ u := by
  sorry

end CharacterAnchorsChallenge
