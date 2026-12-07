module

public import QuartetComponents.Defs

@[expose] public noncomputable section

set_option autoImplicit false

namespace QuartetComponents

open scoped Classical BigOperators

theorem missed_eq_zero_iff {n : ℕ} (t : Topology n) (S : Finset (Fin n)) :
    missed t S = 0 ↔ hasSplit t S := by
  sorry

theorem projected_candidate_of_score_sum {n : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (P : Profile n) (t : Topology n) (S : Finset (Fin n)) (proxyTree : I → Topology n)
    (hsplit : ∀ i, hasSplit (proxyTree i) S)
    (hsum : Fintype.card I * (score P t + P.card * missed t S) ≤ ∑ i, score P (proxyTree i)) :
    ∃ u : Topology n, hasSplit u S ∧ score P t + P.card * missed t S ≤ score P u := by
  sorry

theorem allSplits_of_projection_bound {n : ℕ} (P : Profile n) (hp : 0 < P.card)
    (t : Topology n) (ht : optimal P t)
    (hprojection : ∀ S, shared P S → ∃ u : Topology n, hasSplit u S ∧
      score P t + P.card * missed t S ≤ score P u) : eligible P t := by
  sorry

theorem scoreParts_of_partition {n : ℕ} (P : Profile n) (o : Fin n) (t : Topology n)
    (hfixed : ∀ Q : Quad n, (∀ S ∈ vertices P o, ¬ centered P o S Q) →
      ∀ u ∈ P, u.val Q = t.val Q)
    (hunique : ∀ Q : Quad n, ∀ S ∈ vertices P o, ∀ T ∈ vertices P o,
      centered P o S Q → centered P o T Q → S = T) :
    score P t = P.card * fixedCount P o + ∑ S ∈ vertices P o, localScore P o S t := by
  sorry

theorem proxy_marginal_sum {A B : Type*} [Fintype A] [Fintype B]
    (left : A → ℕ) (right : B → ℕ) (fixed gain : ℕ) :
    (∑ a, ∑ b, (fixed + gain + Fintype.card A * left a + Fintype.card B * right b)) =
      Fintype.card A * Fintype.card B * (fixed + gain + (∑ a, left a) + ∑ b, right b) := by
  sorry

theorem additiveOptimal_iff_coordinates {ι : Type*} [Fintype ι] {α : ι → Type*}
    (f : ∀ i, α i → ℕ) (x : ∀ i, α i) :
    globalBest f x ↔ ∀ i, localBest (f i) (x i) := by
  sorry

theorem additiveOptimal_count {ι : Type*} [Fintype ι] {α : ι → Type*}
    (f : ∀ i, α i → ℕ) :
    Nat.card {x : (∀ i, α i) // globalBest f x} = ∏ i, Nat.card {x : α i // localBest (f i) x} := by
  sorry

theorem recurrence (d : ℕ) (w : Weights d) (U : Finset (Fin d)) (hu : 2 ≤ U.card) :
    state w U = sSup {z : ℕ | ∃ A B : Finset (Fin d), A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ A ∪ B = U ∧ z = state w A + state w B + tripWeight w A B} := by
  sorry

theorem accumulate_tripCount {n : ℕ} (w : Weights n) (t : Shape n) :
    accumulate w t = ∑ Q : Quad n, ∑ j : Fin 3, tripCount Q j t * w Q j := by
  sorry

theorem doubleScore_of_two_anchors {n : ℕ} (w : Weights n) (t : Shape n) (r : Quad n → Fin 3)
    (hanchors : ∀ Q j, tripCount Q j t = if r Q = j then 2 else 0) :
    accumulate w t = 2 * ∑ Q : Quad n, w Q (r Q) := by
  sorry

end QuartetComponents
