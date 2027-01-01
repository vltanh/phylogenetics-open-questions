module

public import EditRadius.Sizes

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 7** (`lem:search`). A search that always has a new correct key unless successful reaches a successful state. -/
theorem reach {κ : Type} [DecidableEq κ] (moves : Finset κ → Finset κ)
    (K : Finset κ) (ok : Finset κ → Prop) (d : ℕ) (bound : K.card ≤ d)
    (progress : ∀ J ⊆ K, ok J ∨ ∃ a ∈ moves J, a ∈ K ∧ a ∉ J) :
    ∃ J ∈ visits moves d ∅, ok J := by
  have search (n : ℕ) (J : Finset κ) (sub : J ⊆ K) (left : (K \ J).card ≤ n) :
      ∃ L ∈ visits moves n J, ok L := by
    induction n generalizing J with
    | zero =>
      refine ⟨J, by simp [visits], ?_⟩
      rcases progress J sub with good | ⟨a, _, ha, miss⟩
      · exact good
      exact (left.not_gt (card_pos.mpr ⟨a, mem_sdiff.mpr ⟨ha, miss⟩⟩)).elim
    | succ n ih =>
      rcases progress J sub with good | ⟨a, move, ha, miss⟩
      · exact ⟨J, by simp [visits], good⟩
      have fewer : (K \ insert a J).card ≤ n := by
        rw [sdiff_insert, card_erase_of_mem (mem_sdiff.mpr ⟨ha, miss⟩)]
        omega
      obtain ⟨L, hL, good⟩ := ih (insert a J) (insert_subset ha sub) fewer
      rw [visits]
      exact ⟨L, mem_insert.mpr (.inr (mem_biUnion.mpr ⟨a, move, hL⟩)), good⟩
  exact search d ∅ (empty_subset _) (by simpa using bound)

theorem branch_bound (B d : ℕ) : B*(B+1)^d + 1 ≤ (B+1)^(d+1) := by
  rw [pow_succ', add_mul, one_mul]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.succ_pos _)) _

/-- **Lemma 7** (`lem:search`). Bound on distinct states for a search with bounded branching and depth. -/
theorem visits_bound {κ : Type} [DecidableEq κ] (moves : Finset κ → Finset κ)
    (B : ℕ) (arity : ∀ J, (moves J).card ≤ B) (d : ℕ) (J : Finset κ) :
    (visits moves d J).card ≤ (B+1)^d := by
  induction d generalizing J with
  | zero => simp [visits]
  | succ d ih =>
    rw [visits]
    refine (card_insert_le ..).trans (le_trans ?_ (branch_bound B d))
    apply Nat.add_le_add_right
    exact (card_biUnion_le_card_mul _ _ _ fun a _ => ih (insert a J)).trans
      (Nat.mul_le_mul_right _ (arity J))

theorem codes_iff (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) (xs : List α) :
    xs ∈ codes α d ↔ xs.length ≤ d := by
  induction d generalizing xs with
  | zero => simp [codes]
  | succ d ih => cases xs <;> simp [codes, ih]

/-- **Lemma 4** (`lem:profile`). Bound on the number of lists of labels of bounded length. -/
theorem codes_bound (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) :
    (codes α d).card ≤ (Fintype.card α + 1)^d := by
  induction d with
  | zero => simp [codes]
  | succ d ih =>
    rw [codes]
    refine (card_insert_le ..).trans (le_trans ?_ (branch_bound _ d))
    apply Nat.add_le_add_right
    refine card_image_le.trans ?_
    rw [card_product, card_univ]
    exact Nat.mul_le_mul_left _ ih

end EditRadius
