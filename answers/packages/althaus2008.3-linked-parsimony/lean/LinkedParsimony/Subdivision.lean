module

public import LinkedParsimony.Structure

set_option autoImplicit false

@[expose] public section

namespace LinkedParsimony

variable {A : Type*}

theorem walkCost_nonnegative (c : A → A → ℚ) (hc : ∀ a b, 0 ≤ c a b)
    (a : A) (xs : List A) : 0 ≤ walkCost c a xs := by
  induction xs generalizing a with
  | nil => simp [walkCost]
  | cons b xs ih => exact add_nonneg (hc a b) (ih b)

theorem walkCost_split (c : A → A → ℚ) (a b : A) (xs ys : List A) :
    walkCost c a (xs ++ b :: ys) =
      walkCost c a (xs ++ [b]) + walkCost c b ys := by
  induction xs generalizing a with
  | nil => simp [walkCost]
  | cons x xs ih => simp only [List.cons_append, walkCost, ih, add_assoc]

/-- Delete cycles while preserving both endpoints and not increasing mutation cost. -/
theorem simple_walk_replacement (c : A → A → ℚ)
    (hc : ∀ a b, 0 ≤ c a b) (a : A) (xs : List A) :
    ∃ ys, (a :: ys).Nodup ∧
      (∀ z ∈ ys, z ∈ xs) ∧
      (a :: ys).getLast? = (a :: xs).getLast? ∧
      walkCost c a ys ≤ walkCost c a xs := by
  classical
  have main : ∀ n : ℕ, ∀ xs : List A, xs.length = n → ∀ a : A,
      ∃ ys, (a :: ys).Nodup ∧
        (∀ z ∈ ys, z ∈ xs) ∧
        (a :: ys).getLast? = (a :: xs).getLast? ∧
        walkCost c a ys ≤ walkCost c a xs := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro xs hlen a
        by_cases ha : a ∈ xs
        · obtain ⟨left, right, hx⟩ := List.mem_iff_append.mp ha
          subst xs
          have hshort : right.length < n := by
            simp only [List.length_append, List.length_cons] at hlen
            omega
          obtain ⟨ys, hnd, hsub, hend, hcost⟩ := ih right.length hshort right rfl a
          refine ⟨ys, hnd, ?_, ?_, ?_⟩
          · intro z hz
            have hr := hsub z hz
            simp only [List.mem_append, List.mem_cons]
            exact Or.inr (Or.inr hr)
          · have hfull : (a :: (left ++ a :: right)).getLast? =
                (a :: right).getLast? := by
              simpa only [List.cons_append] using
                List.getLast?_append_cons (a :: left) a right
            exact hend.trans hfull.symm
          · rw [walkCost_split]
            have hcycle := walkCost_nonnegative c hc a (left ++ [a])
            linarith
        · cases xs with
          | nil => exact ⟨[], by simp, by simp, rfl, le_rfl⟩
          | cons b tail =>
              have hshort : tail.length < n := by
                simp only [List.length_cons] at hlen
                omega
              obtain ⟨ys, hnd, hsub, hend, hcost⟩ :=
                ih tail.length hshort tail rfl b
              have hsub' : ∀ z ∈ b :: ys, z ∈ b :: tail := by
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem b (hsub z hz)
              refine ⟨b :: ys, ?_, hsub', ?_, ?_⟩
              · exact List.nodup_cons.mpr ⟨fun hmem => ha (hsub' a hmem), hnd⟩
              · simpa only [List.getLast?_cons_cons] using hend
              · simpa only [walkCost] using add_le_add_right hcost (c a b)
  exact main xs.length xs rfl a

/-- Arbitrarily long mutation histories reduce to at most q-1 edges. -/
theorem bounded_subdivision (c : A → A → ℚ) [Fintype A]
    (hc : ∀ a b, 0 ≤ c a b) (a : A) (xs : List A) :
    ∃ ys, ys.length + 1 ≤ Fintype.card A ∧
      (a :: ys).getLast? = (a :: xs).getLast? ∧
      walkCost c a ys ≤ walkCost c a xs := by
  obtain ⟨ys, hnd, _, hend, hcost⟩ := simple_walk_replacement c hc a xs
  refine ⟨ys, ?_, hend, hcost⟩
  exact hnd.length_le_card

theorem constant_padding_zero (c : A → A → ℚ) (hc : ∀ a, c a a = 0)
    (a : A) (k : ℕ) : walkCost c a (List.replicate k a) = 0 := by
  induction k with
  | zero => simp [walkCost]
  | succ k ih => simp only [List.replicate_succ, walkCost, hc, ih, zero_add]

end LinkedParsimony
