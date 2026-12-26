module

public import Mathlib

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DistanceSplit

/- Finite separator calculus. A face deletes one of five distinct taxa. -/
def face {α : Type*} [DecidableEq α] (x : Fin 5 ↪ α) (i : Fin 5) : Finset α :=
  (Finset.univ.erase i).map x

abbrev Crossing {α : Type*} [DecidableEq α] (c : α → Bool) (q : Finset α) : Prop :=
  (q.filter (fun a => c a = true)).card = 2

abbrev LocalCrossing (c : Fin 5 → Bool) (i : Fin 5) : Prop :=
  ((Finset.univ.erase i).filter (fun j => c j = true)).card = 2

/-- The five-taxon inference calculus. The third-B constructor permits an already
derived B-face; the published rule is the subcase where that face is an initial seed. -/
inductive BClosure {α : Type*} [DecidableEq α]
    (seed : Finset α → Prop) (separated : (Fin 5 ↪ α) → Fin 5 → Prop) :
    Finset α → Prop
  | initial {q : Finset α} : seed q → BClosure seed separated q
  | ofThird (x : Fin 5 ↪ α) (k : Fin 5) (hk₀ : k ≠ 0) (hk₄ : k ≠ 4)
      (h₀ : BClosure seed separated (face x 0))
      (h₄ : BClosure seed separated (face x 4))
      (hₖ : BClosure seed separated (face x k)) (i : Fin 5) :
      BClosure seed separated (face x i)
  | ofSeparated (x : Fin 5 ↪ α) (k : Fin 5) (hk₀ : k ≠ 0) (hk₄ : k ≠ 4)
      (h₀ : BClosure seed separated (face x 0))
      (h₄ : BClosure seed separated (face x 4))
      (hsep : separated x k) (i : Fin 5) :
      BClosure seed separated (face x i)

/- Exact quartet mixtures. The common pendant sum is p, the positive middle
path length is t, and top is the unrooted topology in a displayed state. -/
def statePair {S : Type*} (p t : S → ℝ) (top : S → Fin 3) (s : S) (i : Fin 3) : ℝ :=
  p s + if top s = i then 0 else 2 * t s

def meanPair {S : Type*} [Fintype S] (w p t : S → ℝ)
    (top : S → Fin 3) (i : Fin 3) : ℝ := ∑ s, w s * statePair p t top s i

def commonBase {S : Type*} [Fintype S] (w p t : S → ℝ) : ℝ :=
  ∑ s, w s * (p s + 2 * t s)

def internalContribution {S : Type*} [Fintype S] (w t : S → ℝ)
    (top : S → Fin 3) (i : Fin 3) : ℝ :=
  ∑ s, if top s = i then w s * t s else 0

def FourPointAt (S : Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  S i ≤ S j ∧ S j = S k

/- Independent parental switching and its polynomial representation. -/
def switchingWeight {H : Type*} [Fintype H] (g : H → ℝ) (s : H → Bool) : ℝ :=
  ∏ h, if s h then g h else 1 - g h

def boundary {H : Type*} (s : H → Bool) : H → ℝ := fun h => if s h then 1 else 0

def pathLength {H E : Type*} [Fintype E]
    (c : (H → Bool) → E → ℝ) (l : E → ℝ) (s : H → Bool) : ℝ :=
  ∑ e, c s e * l e

def switchingWeightPoly {H E : Type*} [Fintype H] (s : H → Bool) :
    MvPolynomial (H ⊕ E) ℝ :=
  ∏ h, if s h then MvPolynomial.X (Sum.inl h) else 1 - MvPolynomial.X (Sum.inl h)

def pathPoly {H E : Type*} [Fintype E]
    (c : (H → Bool) → E → ℝ) (s : H → Bool) : MvPolynomial (H ⊕ E) ℝ :=
  ∑ e, MvPolynomial.C (c s e) * MvPolynomial.X (Sum.inr e)

def pairPoly {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (i : Fin 3) : MvPolynomial (H ⊕ E) ℝ :=
  ∑ s : H → Bool, switchingWeightPoly s *
    (pathPoly p s + if top s = i then 0 else 2 * pathPoly t s)

def differencePoly {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (i j : Fin 3) : MvPolynomial (H ⊕ E) ℝ := pairPoly p t top i - pairPoly p t top j

def pairLeft : Fin 3 → Fin 3 := ![0, 0, 1]
def pairRight : Fin 3 → Fin 3 := ![1, 2, 2]

/-- Q indexes exactly those quartets with at least two displayed topologies. -/
def exceptionPoly {Q H E : Type*} [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3) :
    MvPolynomial (H ⊕ E) ℝ :=
  ∏ q, ∏ k : Fin 3, differencePoly (p q) (t q) (top q) (pairLeft k) (pairRight k)

end DistanceSplit

namespace DistanceSplitChallenge

open DistanceSplit

theorem five_taxon_separator_table :
    ∀ c : Fin 5 → Bool, ¬ LocalCrossing c 0 → ¬ LocalCrossing c 4 →
      ∀ k : Fin 5, k ≠ 0 → k ≠ 4 →
        (¬ LocalCrossing c k ∨ c 0 ≠ c 4) → ∀ i : Fin 5, ¬ LocalCrossing c i := by
  sorry

theorem crossing_face {α : Type*} [DecidableEq α] (c : α → Bool)
    (x : Fin 5 ↪ α) (i : Fin 5) :
    Crossing c (face x i) ↔ LocalCrossing (fun j => c (x j)) i := by
  sorry

theorem closure_preserves_separator {α : Type*} [DecidableEq α]
    (seed : Finset α → Prop) (separated : (Fin 5 ↪ α) → Fin 5 → Prop)
    (c : α → Bool)
    (hseed : ∀ q, seed q → ¬ Crossing c q)
    (hsep : ∀ x k, separated x k → Crossing c (face x k) → c (x 0) ≠ c (x 4))
    {q : Finset α} (h : BClosure seed separated q) : ¬ Crossing c q := by
  sorry

theorem mean_pair_formula {S : Type*} [Fintype S]
    (w p t : S → ℝ) (top : S → Fin 3) (i : Fin 3) :
    meanPair w p t top i = commonBase w p t - 2 * internalContribution w t top i := by
  sorry

theorem contribution_positive {S : Type*} [Fintype S]
    (w t : S → ℝ) (top : S → Fin 3) (i : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hs : ∃ s, top s = i) : 0 < internalContribution w t top i := by
  sorry

theorem contribution_zero {S : Type*} [Fintype S]
    (w t : S → ℝ) (top : S → Fin 3) (i : Fin 3)
    (hi : ∀ s, top s ≠ i) : internalContribution w t top i = 0 := by
  sorry

theorem one_topology_four_point {S : Type*} [Fintype S] [Nonempty S]
    (w p t : S → ℝ) (top : S → Fin 3) (i j k : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hs : ∀ s, top s = i) (hij : i ≠ j) (hik : i ≠ k) :
    meanPair w p t top i < meanPair w p t top j ∧
      meanPair w p t top j = meanPair w p t top k := by
  sorry

theorem two_topology_unique_max {S : Type*} [Fintype S]
    (w p t : S → ℝ) (top : S → Fin 3) (i j k : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hi : ∃ s, top s = i) (hj : ∃ s, top s = j)
    (hk : ∀ s, top s ≠ k) :
    meanPair w p t top i < meanPair w p t top k ∧
      meanPair w p t top j < meanPair w p t top k := by
  sorry

theorem switching_weight_positive {H : Type*} [Fintype H]
    (g : H → ℝ) (hg₀ : ∀ h, 0 < g h) (hg₁ : ∀ h, g h < 1) (s : H → Bool) :
    0 < switchingWeight g s := by
  sorry

theorem switching_weight_boundary {H : Type*} [Fintype H] [DecidableEq H]
    (s t : H → Bool) : switchingWeight (boundary s) t = if t = s then 1 else 0 := by
  sorry

theorem boundary_mean {H : Type*} [Fintype H] [DecidableEq H]
    (s : H → Bool) (f : (H → Bool) → ℝ) :
    (∑ t : H → Bool, switchingWeight (boundary s) t * f t) = f s := by
  sorry

theorem pair_poly_evaluation {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (g : H → ℝ) (l : E → ℝ) (i : Fin 3) :
    MvPolynomial.eval (Sum.elim g l) (pairPoly p t top i) =
      meanPair (switchingWeight g) (pathLength p l) (pathLength t l) top i := by
  sorry

theorem difference_at_boundary {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (s : H → Bool) (i j : Fin 3) :
    MvPolynomial.eval (Sum.elim (boundary s) l) (differencePoly p t top i j) =
      statePair (pathLength p l) (pathLength t l) top s i -
        statePair (pathLength p l) (pathLength t l) top s j := by
  sorry

theorem difference_poly_nonzero_witness {H E : Type*}
    [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (s : H → Bool) (i j : Fin 3)
    (hij : i ≠ j) (hs : top s = i ∨ top s = j) (ht : 0 < pathLength t l s) :
    differencePoly p t top i j ≠ 0 := by
  sorry

theorem two_topologies_hit_pair : ∀ i j u v : Fin 3, i ≠ j → u ≠ v →
    u = i ∨ u = j ∨ v = i ∨ v = j := by
  sorry

theorem mixed_difference_nonzero {H E : Type*}
    [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ s, 0 < pathLength t l s)
    (hm : ∃ u v, top u ≠ top v) (i j : Fin 3) (hij : i ≠ j) :
    differencePoly p t top i j ≠ 0 := by
  sorry

theorem pair_indices_distinct : ∀ k : Fin 3, pairLeft k ≠ pairRight k := by
  sorry

theorem pair_indices_complete : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3,
    (i = pairLeft k ∧ j = pairRight k) ∨ (i = pairRight k ∧ j = pairLeft k) := by
  sorry

theorem exception_polynomial_nonzero {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ q s, 0 < pathLength (t q) l s)
    (hm : ∀ q, ∃ u v, top q u ≠ top q v) : exceptionPoly p t top ≠ 0 := by
  sorry

theorem off_exception_pairwise {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (g : H → ℝ) (l : E → ℝ)
    (he : MvPolynomial.eval (Sum.elim g l) (exceptionPoly p t top) ≠ 0)
    (q : Q) (i j : Fin 3) (hij : i ≠ j) :
    meanPair (switchingWeight g) (pathLength (p q) l) (pathLength (t q) l) (top q) i ≠
      meanPair (switchingWeight g) (pathLength (p q) l) (pathLength (t q) l) (top q) j := by
  sorry

theorem distinct_pair_sums_reject_four_point (S : Fin 3 → ℝ)
    (hS : ∀ i j, i ≠ j → S i ≠ S j) (i j k : Fin 3) (hjk : j ≠ k) :
    ¬ FourPointAt S i j k := by
  sorry

theorem pair_sum_error (a b A B ε : ℝ) (hε : 0 ≤ ε)
    (ha : |a - A| ≤ ε) (hb : |b - B| ≤ ε) :
    |(a + b) - (A + B)| ≤ 2 * ε := by
  sorry

theorem stable_pair_equality {I : Type*} (S R : I → ℝ) (ε δ : ℝ)
    (hε : 0 ≤ ε) (herr : ∀ i, |R i - S i| ≤ 2 * ε)
    (hgap : ∀ i j, S i ≠ S j → δ ≤ |S i - S j|)
    (hmargin : 8 * ε < δ) (i j : I) :
    |R i - R j| ≤ 4 * ε ↔ S i = S j := by
  sorry

theorem stable_pair_order {I : Type*} (S R : I → ℝ) (ε δ : ℝ)
    (hε : 0 ≤ ε) (herr : ∀ i, |R i - S i| ≤ 2 * ε)
    (hgap : ∀ i j, S i ≠ S j → δ ≤ |S i - S j|)
    (hmargin : 8 * ε < δ) (i j : I) (hij : S i < S j) : R i < R j := by
  sorry

end DistanceSplitChallenge
