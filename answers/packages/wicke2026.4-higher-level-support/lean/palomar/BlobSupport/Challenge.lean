module

public import BlobSupport.Model

public noncomputable section

set_option warningAsError false

open scoped BigOperators

namespace BlobSupport
attribute [local instance] Classical.propDecidable

theorem centre_move {V : Type*} {C : V → Type*}
    (toward : V → V → V) (accept : (u : V) → C u → V → Prop)
    (choice : (u : V) → C u) (v p : V) (different : v ≠ p)
    (nextPort : toward v p = p)
    (otherPorts : ∀ u, u ≠ v → u ≠ p → toward u v = toward u p)
    (hv : centre toward accept choice v) :
    centre toward accept choice p ↔ accept v (choice v) p := by
  sorry

theorem unique_canonical_centre {V : Type*} [Finite V] {C : V → Type*}
    (toward : V → V → V) (parent : V → Option V) (depth : V → ℕ)
    (accept : (u : V) → C u → V → Prop) (choice : (u : V) → C u)
    (towardParent : ∀ v p, parent v = some p → toward v p = p)
    (depthParent : ∀ v p, parent v = some p → depth p < depth v)
    (awayFromEdge : ∀ v p, parent v = some p → ∀ u, u ≠ v → u ≠ p →
      toward u v = toward u p)
    (compare : ∀ v u, v ≠ u →
      (∃ p, parent v = some p ∧ toward v u = p) ∨
      (∃ p, parent u = some p ∧ toward u v = p)) :
    (∃ v, centre toward accept choice v) ↔ ∃! v, owner toward parent accept choice v := by
  sorry

theorem partition_by_owner {V : Type*} [Fintype V] {C : V → Type*}
    [∀ u, Fintype (C u)] [Fintype ((u : V) → C u)]
    (toward : V → V → V) (parent : V → Option V)
    (accept : (u : V) → C u → V → Prop) (w : Sigma C → ℚ)
    (uniqueOwner : ∀ choice : (u : V) → C u, (∃ v, centre toward accept choice v) ↔
      ∃! v, owner toward parent accept choice v) :
    partition toward accept w =
      ∑ v, ∏ u, localMass (localCondition toward parent accept v) w u := by
  sorry

theorem directed_message_factor {V : Type*} [Fintype V] [DecidableEq V] {C : V → Type*}
    [∀ u, Fintype (C u)] (toward : V → V → V)
    (accept : (u : V) → C u → V → Prop) (w : Sigma C → ℚ)
    (input target : V) (children : Finset V) (side : V → Finset V)
    (disjoint : ∀ i ∈ children, ∀ j ∈ children, i ≠ j → Disjoint (side i) (side j))
    (freeInput : ∀ i ∈ children, input ∉ side i)
    (_nextPort : toward input target = target)
    (sidePorts : ∀ i ∈ children, ∀ u ∈ side i, toward u target = toward u input) :
    entryMessage toward accept w (insert input (children.biUnion side)) target =
      localMass (fun u c => accept u c (toward u target)) w input *
        ∏ i ∈ children, entryMessage toward accept w (side i) input := by
  sorry

theorem template_marginal_finite_derivative {V : Type*} [Fintype V] {C : V → Type*}
    [Fintype ((u : V) → C u)] (toward : V → V → V)
    (accept : (u : V) → C u → V → Prop) (w : Sigma C → ℚ) (v : V) (entry : C v) :
    templateMass toward accept w v entry =
      w ⟨v, entry⟩ *
        (partition toward accept (fun k => w k + if k = (⟨v, entry⟩ : Sigma C) then 1 else 0)
          - partition toward accept w) := by
  sorry

theorem majority_filters_intersect {V I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (subtree : I → Set V) (highest : I → V) (depth : V → ℕ)
    (sample : J → V) (w : J → ℚ) (nonnegative : ∀ j, 0 ≤ w j)
    (_positive : 0 < ∑ j, w j)
    (_highestMem : ∀ i, highest i ∈ subtree i)
    (pathLaw : ∀ i j x, x ∈ subtree i → x ∈ subtree j →
      depth (highest i) ≤ depth (highest j) → highest j ∈ subtree i)
    (strictMajority : ∀ i, (∑ j, w j) / 2 < ∑ j, if sample j ∈ subtree i then w j else 0) :
    ∃ r, ∀ i, r ∈ subtree i := by
  sorry

theorem nested_level_two_counts :
    (∑ x : Fin 3, ∑ y : Fin 3,
      if witnessAllowed x y then witnessWeight x * witnessWeight y else 0) = 84 ∧
    (∑ y : Fin 3, if witnessAllowed 0 y then witnessWeight 0 * witnessWeight y else 0) = 24 ∧
    ¬ witnessAllowed 0 0 := by
  sorry

end BlobSupport
