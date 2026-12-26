module

public import NoisyOrder.Main

@[expose] public section

namespace NoisyOrderChallenge

open Finset NoisyOrder

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {J : Type*} [Fintype J]

theorem literal_breaks_eq (C : Edges α) (hC : Valid C) (S : Finset α) :
    literalBreaks C (bitColumn S) = breaks C S := by
  exact NoisyOrder.literal_breaks_eq C hC S

theorem regular_handshake (A : Edges α) (hA : Valid A) (d : ℕ)
    (hd : ∀ a, degree A a = d) : 2 * A.card = d * Fintype.card α := by
  exact NoisyOrder.regular_handshake A hA d hd

theorem circle_card (C : Edges α) (hC : Circular C) : C.card = Fintype.card α := by
  exact NoisyOrder.circle_card C hC

theorem doubleton_breaks (C : Edges α) (hC : Circular C) (S : Finset α)
    (hS : S.card = 2) : breaks C S = if S ∈ C then 2 else 4 := by
  exact NoisyOrder.doubleton_breaks C hC S hS

theorem shuffle_winners (C : Edges α) (hC : Circular C) (S : Finset α)
    (hS : S.card = 2) :
    (pairPatterns.filter fun T => breaks C S < breaks C T) =
      if S ∈ C then pairPatterns \ C else ∅ := by
  exact NoisyOrder.shuffle_winners C hC S hS

theorem exact_score (hn : 4 ≤ Fintype.card α) (C : Edges α) (hC : Circular C)
    (S : Finset α) (hS : S.card = 2) :
    exactScore C S = if S ∈ C then adjacencyScore (Fintype.card α) else 0 := by
  exact NoisyOrder.exact_score hn C hC S hS

theorem adjacency_score_range (hn : 4 ≤ Fintype.card α) :
    0 < adjacencyScore (Fintype.card α) ∧ adjacencyScore (Fintype.card α) < 1 := by
  exact NoisyOrder.adjacency_score_range hn

theorem four_fifths_cutoff (hn : 12 ≤ Fintype.card α) :
    (4 / 5 : ℚ) < adjacencyScore (Fintype.card α) := by
  exact NoisyOrder.four_fifths_cutoff hn

theorem retention_iff (hn : 4 ≤ Fintype.card α) (C : Edges α) (hC : Circular C)
    (S : Finset α) (hS : S.card = 2) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    τ ≤ exactScore C S ↔ S ∈ C := by
  exact NoisyOrder.retention_iff hn C hC S hS τ hτ hcut

theorem strict_retention_iff (hn : 4 ≤ Fintype.card α) (C : Edges α) (hC : Circular C)
    (S : Finset α) (hS : S.card = 2) (τ : ℚ) (hτ : 0 ≤ τ)
    (hcut : τ < adjacencyScore (Fintype.card α)) :
    τ < exactScore C S ↔ S ∈ C := by
  exact NoisyOrder.strict_retention_iff hn C hC S hS τ hτ hcut

theorem retained_eq_inter (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) : retained C A τ = A ∩ C := by
  exact NoisyOrder.retained_eq_inter hn C A hC hA τ hτ hcut

theorem retained_bound (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card ≤ Fintype.card α := by
  exact NoisyOrder.retained_bound hn C A hC hA τ hτ hcut

theorem retains_n_iff (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card = Fintype.card α ↔ C ⊆ A := by
  exact NoisyOrder.retains_n_iff hn C A hC hA τ hτ hcut

theorem hamiltonian_reduction (hn : 4 ≤ Fintype.card α) (A : Edges α)
    (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    Hamiltonian A ↔ ∃ C, Circular C ∧ (retained C A τ).card = Fintype.card α := by
  exact NoisyOrder.hamiltonian_reduction hn A hA τ hτ hcut

theorem row_ones_eq_degree (A : Edges α) (a : α) : rowOnes A a = degree A a := by
  exact NoisyOrder.row_ones_eq_degree A a

theorem cubic_encoding (A : Edges α) (hA : Valid A)
    (hd : ∀ a, degree A a = 3) :
    (∀ a, rowOnes A a = 3) ∧ 2 * A.card = 3 * Fintype.card α := by
  exact NoisyOrder.cubic_encoding A hA hd

theorem tsp_identity (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card + tourCost12 C A = 2 * Fintype.card α := by
  exact NoisyOrder.tsp_identity hn C A hC hA τ hτ hcut

theorem same_optimum_orders (hn : 4 ≤ Fintype.card α) (C D A : Edges α)
    (hC : Circular C) (hD : Circular D) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card ≤ (retained D A τ).card ↔ tourCost12 D A ≤ tourCost12 C A := by
  exact NoisyOrder.same_optimum_orders hn C D A hC hD hA τ hτ hcut

theorem weighted_tsp_identity (hn : 4 ≤ Fintype.card α) (C : Edges α)
    (hC : Circular C) (P : J → Finset α) (hP : ∀ j, (P j).card = 2)
    (w : J → ℚ) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    weightedRetained C P w τ = weightedTour C P w := by
  exact NoisyOrder.weighted_tsp_identity hn C hC P hP w τ hτ hcut

theorem score_tsp_identity (hn : 4 ≤ Fintype.card α) (C : Edges α)
    (hC : Circular C) (P : J → Finset α) (hP : ∀ j, (P j).card = 2)
    (w : J → ℚ) :
    weightedScore C P w = adjacencyScore (Fintype.card α) * weightedTour C P w := by
  exact NoisyOrder.score_tsp_identity hn C hC P hP w

end NoisyOrderChallenge
