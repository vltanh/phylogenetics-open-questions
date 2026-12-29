module

public import DistanceSplit.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.SplitIfs

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DistanceSplit

/-- `lem:table` The finite color table excludes crossing faces under the inference premises. -/
theorem five_taxon_separator_table :
    ∀ c : Fin 5 → Bool, ¬ LocalCrossing c 0 → ¬ LocalCrossing c 4 →
      ∀ k : Fin 5, k ≠ 0 → k ≠ 4 →
        (¬ LocalCrossing c k ∨ c 0 ≠ c 4) → ∀ i : Fin 5, ¬ LocalCrossing c i := by
  decide

/-- `lem:table` Deleting a taxon transports crossing to the local color table. -/
theorem crossing_face {α : Type*} [DecidableEq α] (c : α → Bool)
    (x : Fin 5 ↪ α) (i : Fin 5) :
    Crossing c (face x i) ↔ LocalCrossing (fun j => c (x j)) i := by
  simp only [Crossing, face, LocalCrossing, Finset.filter_map, Finset.card_map, Function.comp_apply]

/-- `thm:closure` Closure preserves the proposed color separator. -/
theorem closure_preserves_separator {α : Type*} [DecidableEq α]
    (seed : Finset α → Prop) (separated : (Fin 5 ↪ α) → Fin 5 → Prop)
    (c : α → Bool)
    (hseed : ∀ q, seed q → ¬ Crossing c q)
    (hsep : ∀ x k, separated x k → Crossing c (face x k) → c (x 0) ≠ c (x 4))
    {q : Finset α} (h : BClosure seed separated q) : ¬ Crossing c q := by
  induction h with
  | initial hs => exact hseed _ hs
  | ofThird x k hk₀ hk₄ h₀ h₄ hₖ i ih₀ ih₄ ihₖ =>
      have h₀' : ¬ LocalCrossing (fun j => c (x j)) 0 := by
        simpa only [crossing_face] using ih₀
      have h₄' : ¬ LocalCrossing (fun j => c (x j)) 4 := by
        simpa only [crossing_face] using ih₄
      have hₖ' : ¬ LocalCrossing (fun j => c (x j)) k := by
        simpa only [crossing_face] using ihₖ
      rw [crossing_face]
      exact five_taxon_separator_table _ h₀' h₄' k hk₀ hk₄ (Or.inl hₖ') i
  | ofSeparated x k hk₀ hk₄ h₀ h₄ hs i ih₀ ih₄ =>
      have h₀' : ¬ LocalCrossing (fun j => c (x j)) 0 := by
        simpa only [crossing_face] using ih₀
      have h₄' : ¬ LocalCrossing (fun j => c (x j)) 4 := by
        simpa only [crossing_face] using ih₄
      have ht : ¬ LocalCrossing (fun j => c (x j)) k ∨ c (x 0) ≠ c (x 4) := by
        by_cases hc : Crossing c (face x k)
        · exact Or.inr (hsep x k hs hc)
        · left
          simpa only [crossing_face] using hc
      rw [crossing_face]
      exact five_taxon_separator_table _ h₀' h₄' k hk₀ hk₄ ht i

/-- `lem:mixture` Each pair sum is the common base less twice the expected matching middle length. -/
theorem mean_pair_formula {S : Type*} [Fintype S]
    (w p t : S → ℝ) (top : S → Fin 3) (i : Fin 3) :
    meanPair w p t top i = commonBase w p t - 2 * internalContribution w t top i := by
  unfold meanPair statePair commonBase internalContribution
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : top s = i <;> simp [h]
  ring

/-- `lem:mixture` A displayed topology has positive weighted middle length. -/
theorem contribution_positive {S : Type*} [Fintype S]
    (w t : S → ℝ) (top : S → Fin 3) (i : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hs : ∃ s, top s = i) : 0 < internalContribution w t top i := by
  classical
  obtain ⟨s, hs⟩ := hs
  have hnonneg : ∀ a ∈ (Finset.univ : Finset S),
      0 ≤ (if top a = i then w a * t a else 0) := by
    intro a ha
    split_ifs
    · exact le_of_lt (mul_pos (hw a) (ht a))
    · exact le_rfl
  have hle := Finset.single_le_sum hnonneg (Finset.mem_univ s)
  unfold internalContribution
  exact lt_of_lt_of_le (by simpa [hs] using mul_pos (hw s) (ht s)) hle

/-- `lem:mixture` An absent topology contributes zero. -/
theorem contribution_zero {S : Type*} [Fintype S]
    (w t : S → ℝ) (top : S → Fin 3) (i : Fin 3)
    (hi : ∀ s, top s ≠ i) : internalContribution w t top i = 0 := by
  simp [internalContribution, hi]

/-- `lem:mixture` One displayed topology gives its strict four-point orientation. -/
theorem one_topology_four_point {S : Type*} [Fintype S] [Nonempty S]
    (w p t : S → ℝ) (top : S → Fin 3) (i j k : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hs : ∀ s, top s = i) (hij : i ≠ j) (hik : i ≠ k) :
    meanPair w p t top i < meanPair w p t top j ∧
      meanPair w p t top j = meanPair w p t top k := by
  classical
  have hi := contribution_positive w t top i hw ht ⟨Classical.arbitrary S, hs _⟩
  have hj := contribution_zero w t top j (fun s => by simpa [hs s] using hij)
  have hk := contribution_zero w t top k (fun s => by simpa [hs s] using hik)
  simp only [mean_pair_formula, hj, hk]
  exact ⟨by linarith, trivial⟩

/-- `lem:mixture` A missing topology has larger pair sum than either displayed one. -/
theorem two_topology_unique_max {S : Type*} [Fintype S]
    (w p t : S → ℝ) (top : S → Fin 3) (i j k : Fin 3)
    (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hi : ∃ s, top s = i) (hj : ∃ s, top s = j)
    (hk : ∀ s, top s ≠ k) :
    meanPair w p t top i < meanPair w p t top k ∧
      meanPair w p t top j < meanPair w p t top k := by
  have hi' := contribution_positive w t top i hw ht hi
  have hj' := contribution_positive w t top j hw ht hj
  have hk' := contribution_zero w t top k hk
  simp only [mean_pair_formula, hk']
  constructor <;> linarith

/-- `lem:weights` All interior switching weights are positive. -/
theorem switching_weight_positive {H : Type*} [Fintype H]
    (g : H → ℝ) (hg₀ : ∀ h, 0 < g h) (hg₁ : ∀ h, g h < 1) (s : H → Bool) :
    0 < switchingWeight g s := by
  unfold switchingWeight
  apply Finset.prod_pos
  intro h hh
  cases hs : s h
  · simpa [hs] using sub_pos.mpr (hg₁ h)
  · simpa [hs] using hg₀ h

/-- `lem:weights` A corner selects exactly one switching. -/
theorem switching_weight_boundary {H : Type*} [Fintype H] [DecidableEq H]
    (s t : H → Bool) : switchingWeight (boundary s) t = if t = s then 1 else 0 := by
  classical
  by_cases hts : t = s
  · rw [ite_eq_left hts, hts]
    unfold switchingWeight
    apply Finset.prod_eq_one
    intro h hh
    cases hs : s h <;> simp [boundary, hs]
  · rw [ite_eq_right hts]
    obtain ⟨h, hh⟩ : ∃ h, t h ≠ s h := by
      by_contra hn
      push Not at hn
      exact hts (funext hn)
    unfold switchingWeight
    apply Finset.prod_eq_zero (Finset.mem_univ h)
    cases hs : s h <;> cases ht : t h <;> simp_all [boundary]

/-- `lem:weights` A mean at a corner is the selected value. -/
theorem boundary_mean {H : Type*} [Fintype H] [DecidableEq H]
    (s : H → Bool) (f : (H → Bool) → ℝ) :
    (∑ t : H → Bool, switchingWeight (boundary s) t * f t) = f s := by
  classical
  simp [switching_weight_boundary, ite_mul]

/-- `lem:witness` Pair polynomials evaluate to the finite switching means. -/
theorem pair_poly_evaluation {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (g : H → ℝ) (l : E → ℝ) (i : Fin 3) :
    MvPolynomial.eval (Sum.elim g l) (pairPoly p t top i) =
      meanPair (switchingWeight g) (pathLength p l) (pathLength t l) top i := by
  simp [pairPoly, switchingWeightPoly, pathPoly, meanPair, statePair,
    switchingWeight, pathLength, apply_ite]

/-- `lem:witness` At a corner the polynomial difference is the selected state difference. -/
theorem difference_at_boundary {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (s : H → Bool) (i j : Fin 3) :
    MvPolynomial.eval (Sum.elim (boundary s) l) (differencePoly p t top i j) =
      statePair (pathLength p l) (pathLength t l) top s i -
        statePair (pathLength p l) (pathLength t l) top s j := by
  simp only [differencePoly, map_sub, pair_poly_evaluation, meanPair]
  rw [boundary_mean, boundary_mean]

/-- `lem:witness` A switching matching either index witnesses a nonzero difference. -/
theorem difference_poly_nonzero_witness {H E : Type*}
    [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (s : H → Bool) (i j : Fin 3)
    (hij : i ≠ j) (hs : top s = i ∨ top s = j) (ht : 0 < pathLength t l s) :
    differencePoly p t top i j ≠ 0 := by
  intro hz
  have he := difference_at_boundary p t top l s i j
  rw [hz] at he
  simp only [map_zero] at he
  rcases hs with hs | hs
  · simp [statePair, hs, hij] at he
    linarith
  · simp [statePair, hs, Ne.symm hij] at he
    linarith

/-- `lem:mixed` Two distinct resolutions meet any stated pair of indices. -/
theorem two_topologies_hit_pair : ∀ i j u v : Fin 3, i ≠ j → u ≠ v →
    u = i ∨ u = j ∨ v = i ∨ v = j := by
  decide

/-- `lem:mixed` Each mixed quartet has nonzero pair-difference polynomials. -/
theorem mixed_difference_nonzero {H E : Type*}
    [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (top : (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ s, 0 < pathLength t l s)
    (hm : ∃ u v, top u ≠ top v) (i j : Fin 3) (hij : i ≠ j) :
    differencePoly p t top i j ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hm
  rcases two_topologies_hit_pair i j (top u) (top v) hij huv with h | h | h | h
  · exact difference_poly_nonzero_witness p t top l u i j hij (Or.inl h) (ht u)
  · exact difference_poly_nonzero_witness p t top l u i j hij (Or.inr h) (ht u)
  · exact difference_poly_nonzero_witness p t top l v i j hij (Or.inl h) (ht v)
  · exact difference_poly_nonzero_witness p t top l v i j hij (Or.inr h) (ht v)

/-- `thm:poly` The product uses distinct indices. -/
theorem pair_indices_distinct : ∀ k : Fin 3, pairLeft k ≠ pairRight k := by
  decide

/-- `thm:poly` Every unordered comparison occurs in the product. -/
theorem pair_indices_complete : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3,
    (i = pairLeft k ∧ j = pairRight k) ∨ (i = pairRight k ∧ j = pairLeft k) := by
  decide

/-- `thm:poly` The joint exception polynomial is nonzero. -/
theorem exception_polynomial_nonzero {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ q s, 0 < pathLength (t q) l s)
    (hm : ∀ q, ∃ u v, top q u ≠ top q v) : exceptionPoly p t top ≠ 0 := by
  classical
  unfold exceptionPoly
  apply Finset.prod_ne_zero_iff.mpr
  intro q hq
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact mixed_difference_nonzero (p q) (t q) (top q) l (ht q) (hm q)
    (pairLeft k) (pairRight k) (pair_indices_distinct k)

/-- `thm:poly` A nonzero evaluation forces pairwise distinct mixed-quartet sums. -/
theorem off_exception_pairwise {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (g : H → ℝ) (l : E → ℝ)
    (he : MvPolynomial.eval (Sum.elim g l) (exceptionPoly p t top) ≠ 0)
    (q : Q) (i j : Fin 3) (hij : i ≠ j) :
    meanPair (switchingWeight g) (pathLength (p q) l) (pathLength (t q) l) (top q) i ≠
      meanPair (switchingWeight g) (pathLength (p q) l) (pathLength (t q) l) (top q) j := by
  classical
  simp only [exceptionPoly, map_prod] at he
  have hq := Finset.prod_ne_zero_iff.mp he q (Finset.mem_univ q)
  obtain ⟨k, hk⟩ := pair_indices_complete i j hij
  have hf := Finset.prod_ne_zero_iff.mp hq k (Finset.mem_univ k)
  simp only [differencePoly, map_sub, pair_poly_evaluation, sub_ne_zero] at hf
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hf
  · exact Ne.symm hf

/-- `lem:pattern` Pairwise distinct sums exclude every four-point orientation. -/
theorem distinct_pair_sums_reject_four_point (S : Fin 3 → ℝ)
    (hS : ∀ i j, i ≠ j → S i ≠ S j) (i j k : Fin 3) (hjk : j ≠ k) :
    ¬ FourPointAt S i j k := by
  intro h
  exact hS j k hjk h.2

/-- `lem:robust` Two distance errors add to at most twice the budget. -/
theorem pair_sum_error (a b A B ε : ℝ) (_hε : 0 ≤ ε)
    (ha : |a - A| ≤ ε) (hb : |b - B| ≤ ε) :
    |(a + b) - (A + B)| ≤ 2 * ε := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  apply abs_le.mpr
  constructor <;> linarith

/-- `lem:robust` Thresholding recovers the exact equality pattern under the margin. -/
theorem stable_pair_equality {I : Type*} (S R : I → ℝ) (ε δ : ℝ)
    (_hε : 0 ≤ ε) (herr : ∀ i, |R i - S i| ≤ 2 * ε)
    (hgap : ∀ i j, S i ≠ S j → δ ≤ |S i - S j|)
    (hmargin : 8 * ε < δ) (i j : I) :
    |R i - R j| ≤ 4 * ε ↔ S i = S j := by
  have hi := abs_le.mp (herr i)
  have hj := abs_le.mp (herr j)
  constructor
  · intro hclose
    by_contra hne
    have hc := abs_le.mp hclose
    have hsmall : |S i - S j| ≤ 8 * ε := by
      apply abs_le.mpr
      constructor <;> linarith
    have hg := hgap i j hne
    linarith
  · intro heq
    apply abs_le.mpr
    constructor <;> linarith

/-- `lem:robust` The same margin preserves strict comparisons. -/
theorem stable_pair_order {I : Type*} (S R : I → ℝ) (ε δ : ℝ)
    (_hε : 0 ≤ ε) (herr : ∀ i, |R i - S i| ≤ 2 * ε)
    (hgap : ∀ i j, S i ≠ S j → δ ≤ |S i - S j|)
    (hmargin : 8 * ε < δ) (i j : I) (hij : S i < S j) : R i < R j := by
  have hi := abs_le.mp (herr i)
  have hj := abs_le.mp (herr j)
  have hg := hgap i j (ne_of_lt hij)
  rw [abs_of_neg (sub_neg.mpr hij)] at hg
  linarith

end DistanceSplit
