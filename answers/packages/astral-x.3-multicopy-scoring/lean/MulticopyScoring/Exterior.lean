module

public import MulticopyScoring.Model

@[expose] public section

noncomputable section
open Finset MulticopyScoringDraft

namespace MulticopyScoring

/-- `lem:outside` Siblings at nested speciation cuts are disjoint. -/
theorem exterior_pairwise_disjoint {Species : Type*} [DecidableEq Species]
    (siblings toward : ℕ → Finset Species)
    (speciationCuts : ∀ i, Disjoint (siblings i) (toward i))
    (lowerInside : ∀ i j, i < j → siblings j ⊆ toward i) :
    ∀ i j, i < j → Disjoint (siblings i) (siblings j) := by
  intro i j hij
  exact (speciationCuts i).mono_right (lowerInside i j hij)

/-- `lem:outside` A valid sibling update adds intersection counts. -/
theorem exterior_color_pass {Species : Type*} [DecidableEq Species]
    (outside sibling : Finset Species) (color : Species → Fin 3) (i : Fin 3)
    (flag : Bool) (safe : flag = true → Disjoint outside sibling) :
    ColorCount (ExteriorUpdate flag outside sibling) color i =
      ColorCount outside color i + if flag then ColorCount sibling color i else 0 := by
  cases flag with
  | false => simp [ExteriorUpdate]
  | true =>
      simp only [ExteriorUpdate, ite_true, ColorCount, filter_union]
      exact card_union_of_disjoint
        ((safe rfl).mono (filter_subset _ _) (filter_subset _ _))

/-- `prop:tags` Equality of union size and the sum of sizes detects disjoint children. -/
theorem tag_cardinality_test {Species : Type*} [DecidableEq Species]
    (a b : Finset Species) : (a ∪ b).card = a.card + b.card ↔ Disjoint a b := by
  exact card_union_eq_card_add_card

/-- `lem:double` Clear the factor of two for an unbalanced assignment. -/
theorem unbalanced_weight_equivalence (a b c : ℕ) :
    ((a.choose 2 * b + b.choose 2 * a) * c : ℕ) * 2 =
      a * b * c * (a + b - 2) := by
  have h (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_mul, ih, Nat.succ_sub_one]
        cases n with
        | zero => rfl
        | succ n => simp; ring
  cases a with
  | zero => simp
  | succ a =>
      cases b with
      | zero => simp
      | succ b =>
          have ha := h (a+1)
          have hb := h (b+1)
          rw [show a+1+(b+1)-2 = a+b by omega]
          calc
            _ = ((a+1).choose 2 * 2 * (b+1) + (b+1).choose 2 * 2 * (a+1)) * c := by ring
            _ = _ := by rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel]; ring

/-- `thm:dp` Equal scores on the feasible set transfer optimality. -/
theorem transfer_optimality {Tree : Type*}
    (allowed : Set Tree) (exactScore batchScore : Tree → ℕ) (best : Tree)
    (same : ∀ tree ∈ allowed, exactScore tree = batchScore tree)
    (batchOptimal : IsOptimal allowed batchScore best) :
    IsOptimal allowed exactScore best := by
  refine ⟨batchOptimal.1, ?_⟩
  intro tree h
  rw [same tree h, same best batchOptimal.1]
  exact batchOptimal.2 _ h

/-- `thm:coverage` A bound on missing all seeds gives a success lower bound. -/
theorem seed_success_bound (p failure : ℝ) (k : ℕ)
    (missProbability : failure ≤ (1 - p)^k) :
    1 - (1 - p)^k ≤ 1 - failure := by
  exact sub_le_sub_left missProbability 1

end MulticopyScoring
