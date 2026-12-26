module

public import ComponentHistories.Defs
import all ComponentHistories.Defs

public section

open scoped BigOperators
open ComponentHistories

namespace ComponentHistoriesChallenge

private theorem pairRate_lt {q j : ℕ} (hq : 1 ≤ q) (hj : q < j) :
    pairRate q < pairRate j := by
  have hs : q.choose 2 < (q + 1).choose 2 := by
    rw [Nat.choose_succ_succ' q 1, Nat.choose_one_right]
    change q.choose 2 < q + q.choose 2
    omega
  have hmono := Nat.choose_mono 2 (show q + 1 ≤ j by omega)
  unfold pairRate
  exact_mod_cast hs.trans_le hmono

/-- The partial fractions form satisfies the forward equation for one ordered path. -/
theorem edge_path_forward (p q : ℕ) (hq : 1 ≤ q) (hp : q < p) (time : ℝ) :
    HasDerivAt (edgePathWeight p q)
      (edgePathWeight p (q + 1) time - pairRate q * edgePathWeight p q time) time := by
  let all := Finset.Icc q p
  let next := Finset.Icc (q + 1) p
  let exponent (j : ℕ) := Real.exp (-(pairRate j) * time)
  let denominator (s : Finset ℕ) (j : ℕ) :=
    ∏ i ∈ s.erase j, (pairRate i - pairRate j)
  have differentiated (j : ℕ) :
      HasDerivAt (fun t => Real.exp (-(pairRate j) * t) / denominator all j)
        (-(pairRate j) * exponent j / denominator all j) time := by
    have hl : HasDerivAt (fun t : ℝ => -(pairRate j) * t) (-(pairRate j)) time := by
      simpa using (hasDerivAt_id time).const_mul (-(pairRate j))
    simpa [exponent, mul_comm] using hl.exp.div_const (denominator all j)
  have sumDerivative :
      HasDerivAt (edgePathWeight p q)
        (∑ j ∈ all, -(pairRate j) * exponent j / denominator all j) time :=
    HasDerivAt.fun_sum (fun j _ => differentiated j)
  apply sumDerivative.congr_deriv
  change (∑ j ∈ all, -(pairRate j) * exponent j / denominator all j) =
    (∑ j ∈ next, exponent j / denominator next j) -
      pairRate q * ∑ j ∈ all, exponent j / denominator all j
  have hsplit : insert q next = all := Finset.insert_Icc_add_one_left_eq_Icc hp.le
  have result :
      (∑ j ∈ all, (pairRate q - pairRate j) * exponent j / denominator all j) =
        ∑ j ∈ next, exponent j / denominator next j := by
    have qnot : q ∉ next := by simp [next]
    rw [← hsplit, Finset.sum_insert qnot]
    simp only [sub_self, zero_mul, zero_div, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hqlt : q < j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    have factor : pairRate q - pairRate j ≠ 0 := sub_ne_zero.mpr (pairRate_lt hq hqlt).ne
    have qnotErase : q ∉ next.erase j := fun h => qnot (Finset.mem_of_mem_erase h)
    change (pairRate q - pairRate j) * exponent j /
        denominator (insert q next) j = exponent j / denominator next j
    unfold denominator
    rw [Finset.erase_insert_of_ne hqlt.ne, Finset.prod_insert qnotErase]
    exact mul_div_mul_left _ _ factor
  have term (j : ℕ) :
      (pairRate q - pairRate j) * exponent j / denominator all j =
        pairRate q * (exponent j / denominator all j) -
          pairRate j * exponent j / denominator all j := by
    rw [sub_mul, sub_div, mul_div_assoc]
  simp_rw [term, Finset.sum_sub_distrib, ← Finset.mul_sum] at result
  calc
    (∑ j ∈ all, -(pairRate j) * exponent j / denominator all j) =
        -(∑ j ∈ all, pairRate j * exponent j / denominator all j) := by
      simp_rw [neg_mul, neg_div, Finset.sum_neg_distrib]
    _ = _ := by linarith

/-- Exactly one parent is chosen for each independently routed entering block. -/
theorem normalized_reticulation_split {B : Type*} [DecidableEq B]
    (liveBlocks : Finset B) (g : ℝ) (_h0 : 0 ≤ g) (_h1 : g ≤ 1) :
    (∑ selected ∈ liveBlocks.powerset, splitWeight g liveBlocks.card selected.card) = 1 := by
  have h : (∏ _ ∈ liveBlocks, (g + (1 - g))) = (1 : ℝ) := by simp
  rw [Finset.prod_add] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro selected hs
  simp [splitWeight, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hs)]

/-- Jointly condition on the same configuration on both sides of a glued port. -/
theorem glue_then_integrate {X A B R : Type*}
    [Fintype X] [Fintype A] [Fintype B] [CommSemiring R]
    (left : X → A → R) (right : X → B → R) :
    (∑ x : X, (∑ a : A, left x a) * (∑ b : B, right x b)) =
      ∑ outcome : X × A × B, left outcome.1 outcome.2.1 * right outcome.1 outcome.2.2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

/-- A coefficient collects the masses of exactly the outcomes with the given markers. -/
theorem coefficient_of_history {Outcome Tag : Type*} [DecidableEq Tag]
    (outcomes : Finset Outcome) (marks : Outcome → Tag →₀ ℕ)
    (weight : Outcome → ℝ) (wanted : Tag →₀ ℕ) :
    (∑ o ∈ outcomes, MvPolynomial.monomial (marks o) (weight o)).coeff wanted =
      ∑ o ∈ outcomes.filter (fun o => marks o = wanted), weight o := by
  simp [MvPolynomial.coeff_monomial, Finset.sum_filter, eq_comm]

end ComponentHistoriesChallenge
