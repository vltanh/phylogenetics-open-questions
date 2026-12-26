module

public import ToleranceParsimony.Defs

set_option autoImplicit false

public section

namespace ToleranceParsimony

open scoped BigOperators

theorem attachment_cost {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → ℕ) (b : ℕ) (S : Finset σ)
    (nonempty : S.Nonempty) (mins : ∀ x, x ∈ S ↔ f x = b)
    (bound : ∀ x, b ≤ f x) (centre : σ) :
    IsLeast (Set.range fun x => f x + if x = centre then 0 else 1)
      (b + if centre ∈ S then 0 else 1) := by
  sorry

theorem joined_attachment_min {σ : Type*} [DecidableEq σ]
    (p q : RootMask σ) (hp : p.mask.Nonempty) (_hq : q.mask.Nonempty) :
    let cost := fun x : σ => p.inside + q.inside +
      (if x ∈ p.mask then 0 else 1) + (if x ∈ q.mask then 0 else 1)
    IsLeast (Set.range cost) (Joined p q).inside ∧
      (∀ x, x ∈ (Joined p q).mask ↔ cost x = (Joined p q).inside) := by
  sorry

theorem modal_join_gain {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p q : RootMask σ) (rest : List (RootMask σ))
    (h : ∀ a ∈ p :: q :: rest, a.mask.Nonempty) :
    star (p :: q :: rest) = star (Joined p q :: rest) + ModalGain rest p q := by
  sorry

theorem minimax_reaches {V : Type*} (edge : V → V → Prop) (level : V → ℕ)
    (weight : V → V → WithTop ℚ) (start : V) (beta : V → WithTop ℚ)
    (acyclic : ∀ u v, edge u v → level u < level v)
    (h : Need edge weight start beta) (eps : ℚ) (pos : 0 ≤ eps) (v : V) :
    Reaches (fun x y => edge x y ∧ weight x y ≤ (eps : WithTop ℚ)) start v ↔
      beta v ≤ (eps : WithTop ℚ) := by
  sorry

theorem rewarding_sides_nested {α : Type*} [Fintype α] [DecidableEq α]
    (a b : Finset α) (ha : 2 * a.card ≤ Fintype.card α)
    (hb : 2 * b.card ≤ Fintype.card α) (hi : (a ∩ b).Nonempty)
    (hc : compatibleSides a b) : a ⊆ b ∨ b ⊆ a := by
  sorry

theorem crossing_contains_side {α : Type*} [Fintype α] [DecidableEq α]
    (reward pending : Finset α) (hc : compatibleSides reward pending)
    (ha : (reward ∩ pending).Nonempty) (hb : (reward ∩ pendingᶜ).Nonempty) :
    pending ⊆ reward ∨ pendingᶜ ⊆ reward := by
  sorry

theorem example_optimum_score :
    (examplePaths.map (fun path => Score FiveSites path.2)).min? = some 10 := by
  sorry

theorem example_absolute_threshold :
    (exampleOptimumTolerances false).min? = some 1 := by
  sorry

theorem example_relative_threshold :
    (exampleOptimumTolerances true).min? = some (1 / 11 : ℚ) := by
  sorry

end ToleranceParsimony
