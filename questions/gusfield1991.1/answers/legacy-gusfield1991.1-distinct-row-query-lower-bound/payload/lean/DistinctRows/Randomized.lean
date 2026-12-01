module

public import DistinctRows.Queries
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DistinctRows

def failure (expected actual : Bool) : ℝ := if actual = expected then 0 else 1

def errorRate {n m : ℕ} {S : Type*} [Fintype S] (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (M : Matrix n m) (expected : Bool) : ℝ :=
  ∑ s, w s * failure expected ((trees s).run (flatten M))

def expectedCost {n m : ℕ} {S : Type*} [Fintype S] (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (M : Matrix n m) : ℝ :=
  ∑ s, w s * ((trees s).cost (flatten M) : ℝ)

def queryMass {n m : ℕ} {S : Type*} [Fintype S] (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (M : Matrix n m) (q : Cell n m) : ℝ :=
  ∑ s, w s * if q ∈ (trees s).visited (flatten M) then (1 : ℝ) else 0

def RandomCorrect {n m : ℕ} {S : Type*} [Fintype S]
    (P : Matrix n m → Prop) (w : S → ℝ) (trees : S → QueryTree (Cell n m)) (ε : ℝ) : Prop :=
  ∀ M, Distinct M →
    (P M → errorRate w trees M true ≤ ε) ∧
    (¬P M → errorRate w trees M false ≤ ε)

theorem error_query_tradeoff {n m : ℕ} (t : QueryTree (Cell n m))
    (M : Matrix n m) (q : Cell n m) :
    1 ≤ failure true (t.run (flatten M)) + failure false (t.run (flatten (flip M q))) +
      (if q ∈ t.visited (flatten M) then (1 : ℝ) else 0) := by
  by_cases hq : q ∈ t.visited (flatten M)
  · simp only [hq, ↓reduceIte]
    cases t.run (flatten M) <;> cases t.run (flatten (flip M q)) <;> norm_num [failure]
  · rw [if_neg hq, flip_run_eq t M q hq]
    cases t.run (flatten M) <;> norm_num [failure]

theorem queryMass_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (w : S → ℝ) (trees : S → QueryTree (Cell n m)) (M : Matrix n m) (q : Cell n m)
    (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1) (ε : ℝ)
    (hyes : errorRate w trees M true ≤ ε)
    (hno : errorRate w trees (flip M q) false ≤ ε) :
    1 - 2 * ε ≤ queryMass w trees M q := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (error_query_tradeoff (trees s) M q) (hw s))
  simp only [mul_one, mul_add, Finset.sum_add_distrib, hs] at hsum
  change 1 ≤ errorRate w trees M true + errorRate w trees (flip M q) false +
    queryMass w trees M q at hsum
  linarith

theorem hits_le_cost {n m : ℕ} (t : QueryTree (Cell n m)) (M : Matrix n m)
    (C : Finset (Cell n m)) :
    (∑ q ∈ C, if q ∈ t.visited (flatten M) then (1 : ℝ) else 0) ≤
      (t.cost (flatten M) : ℝ) := by
  have hinter : C ∩ t.visited (flatten M) =
      C.filter (fun q => q ∈ t.visited (flatten M)) := by
    ext q
    simp
  have he : (∑ q ∈ C, if q ∈ t.visited (flatten M) then (1 : ℝ) else 0) =
      ((C.filter (fun q => q ∈ t.visited (flatten M))).card : ℝ) := by
    simp [← hinter]
  rw [he]
  have hsub : C.filter (fun q => q ∈ t.visited (flatten M)) ⊆ t.visited (flatten M) := by
    intro q hq; exact (Finset.mem_filter.mp hq).2
  exact_mod_cast (Finset.card_le_card hsub).trans (t.visited_card_le_cost _)

/-- A finite random mixture, with arbitrary real probabilities, has the coupling lower bound. -/
theorem randomized_sensitive_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (w : S → ℝ) (trees : S → QueryTree (Cell n m)) (M : Matrix n m)
    (C : Finset (Cell n m)) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1) (ε : ℝ)
    (hyes : errorRate w trees M true ≤ ε)
    (hno : ∀ q ∈ C, errorRate w trees (flip M q) false ≤ ε) :
    (C.card : ℝ) * (1 - 2 * ε) ≤ expectedCost w trees M := by
  calc
    (C.card : ℝ) * (1 - 2 * ε) = ∑ q ∈ C, (1 - 2 * ε) := by simp [mul_sub]
    _ ≤ ∑ q ∈ C, queryMass w trees M q := by
      apply Finset.sum_le_sum
      intro q hq
      exact queryMass_lower_bound w trees M q hw hs ε hyes (hno q hq)
    _ = ∑ s, w s * (∑ q ∈ C,
        if q ∈ (trees s).visited (flatten M) then (1 : ℝ) else 0) := by
      simp only [queryMass, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ expectedCost w trees M := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (hits_le_cost (trees s) M C) (hw s)

end DistinctRows
