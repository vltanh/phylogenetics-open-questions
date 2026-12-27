module

public import LinkedParsimony.Histories

set_option autoImplicit false

@[expose] public section

namespace LinkedParsimony

/-- Every selected predecessor chain reaches the root, without suppressing vertices. -/
theorem selected_parent_reaches_root (p : ℕ → ℕ)
    (hp : ∀ n, 0 < n → p n < n) (n : ℕ) :
    Relation.ReflTransGen (parentEdge p) n 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n = 0
      · subst n
        exact Relation.ReflTransGen.refl
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hstep : parentEdge p n (p n) := ⟨hnpos, rfl⟩
        exact (Relation.ReflTransGen.single hstep).trans (ih (p n) (hp n hnpos))

/-- The vertex formula from the binary network's incoming/outgoing degree identity. -/
theorem binary_vertex_count (n r t : ℕ)
    (degree_balance : n + 2 * r + t = 2 + r + 2 * t) :
    n + r + t + 1 = 2 * n + 2 * r - 1 := by
  omega

theorem direct_le_walk {A : Type*} (c : A → A → ℚ) (hc : Triangle c)
    (a b : A) (xs : List A) : c a b ≤ walkCost c a (xs ++ [b]) := by
  induction xs generalizing a with
  | nil => simp [walkCost]
  | cons x xs ih =>
      have htri := hc a x b
      have htail := ih x
      simp only [List.cons_append, walkCost]
      linarith

/-- Universal dominance under subdivision is exactly the directed triangle law. -/
theorem subdivision_iff_triangle {A : Type*} (c : A → A → ℚ) :
    (∀ a b xs, c a b ≤ walkCost c a (xs ++ [b])) ↔ Triangle c := by
  constructor
  · intro h a b d
    have htwo := h a d [b]
    simpa [walkCost] using htwo
  · intro h a b xs
    exact direct_le_walk c h a b xs

theorem nonmetric_subdivision_counterexample :
    badCost 0 1 = 3 ∧ walkCost badCost 0 [2, 1] = 2 ∧ ¬Triangle badCost := by
  refine ⟨by norm_num [badCost], by norm_num [walkCost, badCost], ?_⟩
  intro h
  have hbad := h 0 2 1
  norm_num [badCost] at hbad

end LinkedParsimony
