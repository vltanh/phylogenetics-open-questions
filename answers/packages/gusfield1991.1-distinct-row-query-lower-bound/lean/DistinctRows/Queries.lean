module

public import DistinctRows.Defs

@[expose] public section

namespace DistinctRows
namespace QueryTree

theorem run_eq_of_agree {Q : Type*} [DecidableEq Q] (t : QueryTree Q)
    (x y : Q → Bool) (h : ∀ q ∈ t.visited x, y q = x q) : t.run y = t.run x := by
  induction t with
  | answer b => rfl
  | query q t₀ t₁ ih₀ ih₁ =>
    have hq : y q = x q := h q (by simp [visited])
    simp only [run, hq]
    cases hx : x q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih₀
      intro a ha
      apply h
      simp [visited, hx, ha]
    · simp only [↓reduceIte]
      apply ih₁
      intro a ha
      apply h
      simp [visited, hx, ha]

theorem visited_card_le_cost {Q : Type*} [DecidableEq Q] (t : QueryTree Q)
    (x : Q → Bool) : (t.visited x).card ≤ t.cost x := by
  induction t with
  | answer b => simp [visited, cost]
  | query q t₀ t₁ ih₀ ih₁ =>
    cases hx : x q <;> simp only [visited, cost, hx, Bool.false_eq_true, ↓reduceIte]
    · have := Finset.card_insert_le q (t₀.visited x); omega
    · have := Finset.card_insert_le q (t₁.visited x); omega

end QueryTree

theorem flip_run_eq {n m : ℕ} (t : QueryTree (Cell n m)) (M : Matrix n m)
    (q : Cell n m) (hq : q ∉ t.visited (flatten M)) :
    t.run (flatten (flip M q)) = t.run (flatten M) := by
  apply t.run_eq_of_agree
  intro p hp
  have hpq : p ≠ q := by intro he; subst p; exact hq hp
  simp [flatten, flip, hpq]

/-- Any deterministic decision tree must inspect every promise-preserving sensitive entry. -/
theorem sensitive_subset_visited {n m : ℕ} (P : Matrix n m → Prop)
    (M : Matrix n m) (C : Finset (Cell n m))
    (hM : Distinct M) (hP : P M)
    (hC : ∀ q ∈ C, Distinct (flip M q) ∧ ¬P (flip M q))
    (t : QueryTree (Cell n m)) (ht : Correct P t) :
    C ⊆ t.visited (flatten M) := by
  intro q hq
  by_contra hnot
  have he := flip_run_eq t M q hnot
  have hyes : t.run (flatten M) = true := (ht M hM).mpr hP
  have hbad := hC q hq
  exact hbad.2 ((ht (flip M q) hbad.1).mp (he.trans hyes))

theorem sensitive_query_lower_bound {n m : ℕ} (P : Matrix n m → Prop)
    (M : Matrix n m) (C : Finset (Cell n m))
    (hM : Distinct M) (hP : P M)
    (hC : ∀ q ∈ C, Distinct (flip M q) ∧ ¬P (flip M q))
    (t : QueryTree (Cell n m)) (ht : Correct P t) :
    C.card ≤ t.cost (flatten M) := by
  exact (Finset.card_le_card (sensitive_subset_visited P M C hM hP hC t ht)).trans
    (t.visited_card_le_cost _)

end DistinctRows
