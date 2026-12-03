import ToleranceParsimony.Defs

set_option autoImplicit false

namespace ToleranceParsimonyChallenge

open ToleranceParsimony

open scoped BigOperators

theorem attachment_cost {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → ℕ) (b : ℕ) (S : Finset σ)
    (nonempty : S.Nonempty) (mins : ∀ x, x ∈ S ↔ f x = b)
    (bound : ∀ x, b ≤ f x) (centre : σ) :
    IsLeast (Set.range fun x => f x + if x = centre then 0 else 1)
      (b + if centre ∈ S then 0 else 1) := by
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

theorem zero_threshold_perfect {α σ : Type*} [Fintype α] [DecidableEq α]
    [Fintype σ] [DecidableEq σ] (ns : 3 ≤ Fintype.card α)
    (sites : List (Site α σ))
    (data : ∀ s ∈ sites, 0 ≤ s.weight ∧ Binary s)
    (compatible : ∃ U : Forest α, Valid U ∧ U.length = 3 ∧ Perfect sites U)
    (T : Forest α) (hT : Valid T) (arity : T.length = 3) :
    Perfect sites T ↔ ∃ G : Forest α, Valid G ∧ G.length = 3 ∧ SplitEq T G ∧
      Reaches (Allowed sites false 0) Initial G := by
  sorry

theorem refinement_count {α σ : Type*} [Fintype α] [DecidableEq α]
    [Fintype σ] [DecidableEq σ] (ns : 3 ≤ Fintype.card α)
    (sites : List (Site α σ)) (data : ∀ s ∈ sites, 0 ≤ s.weight ∧ Binary s)
    (compatible : ∃ U : Forest α, Valid U ∧ U.length = 3 ∧ Perfect sites U)
    (root : α) :
    let H := Hierarchy sites root
    let keys : Set (Finset (Finset α)) :=
      {K | ∃ T : Forest α, Valid T ∧ T.length = 3 ∧ Perfect sites T ∧ K = SplitKey T}
    keys.ncard = ∏ A ∈ H, ∏ i ∈ Finset.range (Children H A - 1), (2 * i + 1) := by
  sorry

theorem witness_absolute (epsilon : ℚ) (nonnegative : 0 ≤ epsilon) :
    (∃ G : Forest (Fin 5), Valid G ∧ G.length = 3 ∧ Score FiveSites G = 10 ∧
      Reaches (Allowed FiveSites false epsilon) Initial G) ↔ 1 ≤ epsilon := by
  sorry

theorem witness_relative (epsilon : ℚ) (nonnegative : 0 ≤ epsilon) :
    (∃ G : Forest (Fin 5), Valid G ∧ G.length = 3 ∧ Score FiveSites G = 10 ∧
      Reaches (Allowed FiveSites true epsilon) Initial G) ↔ (1 / 11 : ℚ) ≤ epsilon := by
  sorry

end ToleranceParsimonyChallenge
