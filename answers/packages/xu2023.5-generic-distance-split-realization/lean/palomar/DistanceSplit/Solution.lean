module

public import DistanceSplit.Main

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DistanceSplitChallenge

open DistanceSplit

theorem five_taxon_separator_table :
    ∀ c : Fin 5 → Bool, ¬ LocalCrossing c 0 → ¬ LocalCrossing c 4 →
      ∀ k : Fin 5, k ≠ 0 → k ≠ 4 →
        (¬ LocalCrossing c k ∨ c 0 ≠ c 4) → ∀ i : Fin 5, ¬ LocalCrossing c i := by
  exact DistanceSplit.five_taxon_separator_table

theorem crossing_face {α : Type*} [DecidableEq α] (c : α → Bool)
    (x : Fin 5 ↪ α) (i : Fin 5) :
    Crossing c (face x i) ↔ LocalCrossing (fun j => c (x j)) i := by
  exact DistanceSplit.crossing_face c x i

theorem closure_preserves_separator {α : Type*} [DecidableEq α]
    (seed : Finset α → Prop) (separated : (Fin 5 ↪ α) → Fin 5 → Prop)
    (c : α → Bool)
    (hseed : ∀ q, seed q → ¬ Crossing c q)
    (hsep : ∀ x k, separated x k → Crossing c (face x k) → c (x 0) ≠ c (x 4))
    {q : Finset α} (h : BClosure seed separated q) : ¬ Crossing c q := by
  exact DistanceSplit.closure_preserves_separator seed separated c hseed hsep h

theorem mean_pair_formula {S : Type*} [Fintype S]
    (w p t : S → ℝ) (top : S → Fin 3) (i : Fin 3) :
    meanPair w p t top i = commonBase w p t - 2 * internalContribution w t top i := by
  exact DistanceSplit.mean_pair_formula w p t top i

theorem contribution_positive {S : Type*} [Fintype S]
    (w t : S → ℝ) (top : S → Fin 3) (i : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hs : ∃ s, top s = i) : 0 < internalContribution w t top i := by
  exact DistanceSplit.contribution_positive w t top i hw ht hs

theorem contribution_zero {S : Type*} [Fintype S]
    (w t : S → ℝ) (top : S → Fin 3) (i : Fin 3)
    (hi : ∀ s, top s ≠ i) : internalContribution w t top i = 0 := by
  exact DistanceSplit.contribution_zero w t top i hi

theorem one_topology_four_point {S : Type*} [Fintype S] [Nonempty S]
    (w p t : S → ℝ) (top : S → Fin 3) (i j k : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hs : ∀ s, top s = i) (hij : i ≠ j) (hik : i ≠ k) :
    meanPair w p t top i < meanPair w p t top j ∧
      meanPair w p t top j = meanPair w p t top k := by
  exact DistanceSplit.one_topology_four_point w p t top i j k hw ht hs hij hik

theorem two_topology_unique_max {S : Type*} [Fintype S]
    (w p t : S → ℝ) (top : S → Fin 3) (i j k : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hi : ∃ s, top s = i) (hj : ∃ s, top s = j)
    (hk : ∀ s, top s ≠ k) :
    meanPair w p t top i < meanPair w p t top k ∧
      meanPair w p t top j < meanPair w p t top k := by
  exact DistanceSplit.two_topology_unique_max w p t top i j k hw ht hi hj hk

theorem switching_weight_positive {H : Type*} [Fintype H]
    (g : H → ℝ) (hg₀ : ∀ h, 0 < g h) (hg₁ : ∀ h, g h < 1) (s : H → Bool) :
    0 < switchingWeight g s := by
  exact DistanceSplit.switching_weight_positive g hg₀ hg₁ s

theorem switching_weight_boundary {H : Type*} [Fintype H] [DecidableEq H]
    (s t : H → Bool) : switchingWeight (boundary s) t = if t = s then 1 else 0 := by
  exact DistanceSplit.switching_weight_boundary s t

theorem boundary_mean {H : Type*} [Fintype H] [DecidableEq H]
    (s : H → Bool) (f : (H → Bool) → ℝ) :
    (∑ t : H → Bool, switchingWeight (boundary s) t * f t) = f s := by
  exact DistanceSplit.boundary_mean s f

theorem pair_poly_evaluation {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (g : H → ℝ) (l : E → ℝ) (i : Fin 3) :
    MvPolynomial.eval (Sum.elim g l) (pairPoly p t top i) =
      meanPair (switchingWeight g) (pathLength p l) (pathLength t l) top i := by
  exact DistanceSplit.pair_poly_evaluation p t top g l i

theorem difference_at_boundary {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (s : H → Bool) (i j : Fin 3) :
    MvPolynomial.eval (Sum.elim (boundary s) l) (differencePoly p t top i j) =
      statePair (pathLength p l) (pathLength t l) top s i -
        statePair (pathLength p l) (pathLength t l) top s j := by
  exact DistanceSplit.difference_at_boundary p t top l s i j

theorem difference_poly_nonzero_witness {H E : Type*}
    [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (s : H → Bool) (i j : Fin 3)
    (hij : i ≠ j) (hs : top s = i ∨ top s = j) (ht : 0 < pathLength t l s) :
    differencePoly p t top i j ≠ 0 := by
  exact DistanceSplit.difference_poly_nonzero_witness p t top l s i j hij hs ht

theorem two_topologies_hit_pair : ∀ i j u v : Fin 3, i ≠ j → u ≠ v →
    u = i ∨ u = j ∨ v = i ∨ v = j := by
  exact DistanceSplit.two_topologies_hit_pair

theorem mixed_difference_nonzero {H E : Type*}
    [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ s, 0 < pathLength t l s)
    (hm : ∃ u v, top u ≠ top v) (i j : Fin 3) (hij : i ≠ j) :
    differencePoly p t top i j ≠ 0 := by
  exact DistanceSplit.mixed_difference_nonzero p t top l ht hm i j hij

theorem pair_indices_distinct : ∀ k : Fin 3, pairLeft k ≠ pairRight k := by
  exact DistanceSplit.pair_indices_distinct

theorem pair_indices_complete : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3,
    (i = pairLeft k ∧ j = pairRight k) ∨ (i = pairRight k ∧ j = pairLeft k) := by
  exact DistanceSplit.pair_indices_complete

theorem exception_polynomial_nonzero {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ q s, 0 < pathLength (t q) l s)
    (hm : ∀ q, ∃ u v, top q u ≠ top q v) : exceptionPoly p t top ≠ 0 := by
  exact DistanceSplit.exception_polynomial_nonzero p t top l ht hm

theorem off_exception_pairwise {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (g : H → ℝ) (l : E → ℝ)
    (he : MvPolynomial.eval (Sum.elim g l) (exceptionPoly p t top) ≠ 0)
    (q : Q) (i j : Fin 3) (hij : i ≠ j) :
    meanPair (switchingWeight g) (pathLength (p q) l) (pathLength (t q) l) (top q) i ≠
      meanPair (switchingWeight g) (pathLength (p q) l) (pathLength (t q) l) (top q) j := by
  exact DistanceSplit.off_exception_pairwise p t top g l he q i j hij

theorem distinct_pair_sums_reject_four_point (S : Fin 3 → ℝ)
    (hS : ∀ i j, i ≠ j → S i ≠ S j) (i j k : Fin 3) (hjk : j ≠ k) :
    ¬ FourPointAt S i j k := by
  exact DistanceSplit.distinct_pair_sums_reject_four_point S hS i j k hjk

theorem pair_sum_error (a b A B ε : ℝ) (hε : 0 ≤ ε)
    (ha : |a - A| ≤ ε) (hb : |b - B| ≤ ε) :
    |(a + b) - (A + B)| ≤ 2 * ε := by
  exact DistanceSplit.pair_sum_error a b A B ε hε ha hb

theorem stable_pair_equality {I : Type*} (S R : I → ℝ) (ε δ : ℝ)
    (hε : 0 ≤ ε) (herr : ∀ i, |R i - S i| ≤ 2 * ε)
    (hgap : ∀ i j, S i ≠ S j → δ ≤ |S i - S j|)
    (hmargin : 8 * ε < δ) (i j : I) :
    |R i - R j| ≤ 4 * ε ↔ S i = S j := by
  exact DistanceSplit.stable_pair_equality S R ε δ hε herr hgap hmargin i j

theorem stable_pair_order {I : Type*} (S R : I → ℝ) (ε δ : ℝ)
    (hε : 0 ≤ ε) (herr : ∀ i, |R i - S i| ≤ 2 * ε)
    (hgap : ∀ i j, S i ≠ S j → δ ≤ |S i - S j|)
    (hmargin : 8 * ε < δ) (i j : I) (hij : S i < S j) : R i < R j := by
  exact DistanceSplit.stable_pair_order S R ε δ hε herr hgap hmargin i j hij

end DistanceSplitChallenge
