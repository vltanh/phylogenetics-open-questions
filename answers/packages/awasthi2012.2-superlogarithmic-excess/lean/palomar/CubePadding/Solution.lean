module

public import CubePadding.Results

public section

namespace CubePaddingChallenge
open CubePadding

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

theorem spanning_budget_iff (T : Finset (Word α)) (n : ℕ) :
    (∃ E : EdgeSet (ProductWord α β), Spans ProductEdge (productRoot α β) (pad T) E ∧
      E.card ≤ n + Fintype.card β) ↔
    (∃ F : EdgeSet (Word α), Spans UnitEdge ∅ T F ∧ F.card ≤ n) :=
  CubePadding.spanning_budget_iff (β := β) T n

theorem optimal_padding_excess [Fintype α] {T : Finset (Word α)} {F : EdgeSet (Word α)}
    (span : Spans UnitEdge ∅ T F)
    (optimal : ∀ G : EdgeSet (Word α), Spans UnitEdge ∅ T G → F.card ≤ G.card) :
    ∃ E : EdgeSet (ProductWord α β), Spans ProductEdge (productRoot α β) (pad T) E ∧
      (∀ H : EdgeSet (ProductWord α β),
        Spans ProductEdge (productRoot α β) (pad T) H → E.card ≤ H.card) ∧
      E.card = F.card + Fintype.card β ∧
      E.card - (Fintype.card α + Fintype.card β) = F.card - Fintype.card α :=
  CubePadding.optimal_padding_excess (β := β) span optimal

theorem padded_coordinates_vary (T : Finset (Word α)) (root : ∅ ∈ T)
    (vary : ∀ a : α, ∃ x ∈ T, a ∈ x) :
    productRoot α β ∈ pad T ∧
      (∀ a : α, ∃ x ∈ pad (β := β) T, a ∈ x.1) ∧
      (∀ b : β, ∃ x ∈ pad (β := β) T, b ∈ x.2) :=
  CubePadding.padded_coordinates_vary (β := β) T root vary

theorem padded_radius_two (T : Finset (Word α)) (radius : ∀ x ∈ T, x.card ≤ 2) :
    ∀ x ∈ pad (β := β) T, x.1.card + x.2.card ≤ 2 :=
  CubePadding.padded_radius_two (β := β) T radius

end CubePaddingChallenge
