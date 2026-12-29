module

public import RegularCubic.Model

@[expose] public section

namespace RegularCubic

private theorem regularParent_val (d : ℕ) (hd : 3 ≤ d) (e : Fin (5 * d)) :
    (regularParents d e).val = regularParentIndex d e.val := by
  unfold regularParents
  apply Nat.mod_eq_of_lt
  unfold regularParentIndex
  split_ifs <;> omega

private theorem regular_children (d : ℕ) (hd : 3 ≤ d) (v : Fin (5 * d + 1)) :
    let k := (Finset.univ.filter fun e => regularParents d e = v).card
    k = 0 ∨ k = d := by
  classical
  let s := Finset.univ.filter fun e => regularParents d e = v
  let indexes : Finset ℕ :=
    if v.val = 0 then Finset.Ico 0 3 ∪ Finset.Ico 4 (d + 1)
    else if v.val = 1 then Finset.Ico (d + 1) (2 * d + 1)
    else if v.val = 2 then Finset.Ico (2 * d + 1) (3 * d + 1)
    else if v.val = 3 then {3} ∪ Finset.Ico (3 * d + 1) (4 * d)
    else if v.val = 4 then Finset.Ico (4 * d) (5 * d)
    else ∅
  have hindex : s.image Fin.val = indexes := by
    ext n
    have heq : n ∈ s.image Fin.val ↔ ∃ e : Fin (5 * d), (regularParents d e).val = v.val ∧ e.val = n := by
      simp [s, Fin.ext_iff]
    have heq' : (∃ e : Fin (5 * d), (regularParents d e).val = v.val ∧ e.val = n) ↔
        n < 5 * d ∧ regularParentIndex d n = v.val := by
      constructor
      · rintro ⟨e, hp, rfl⟩
        exact ⟨e.isLt, (regularParent_val d hd e).symm.trans hp⟩
      · rintro ⟨hn, hp⟩
        exact ⟨⟨n, hn⟩, (regularParent_val d hd ⟨n, hn⟩).trans hp, rfl⟩
    refine heq.trans (heq'.trans ?_)
    clear heq heq'
    unfold regularParentIndex indexes
    split_ifs <;> norm_num [Finset.mem_union, Finset.mem_Ico] <;> omega
  have hcard : s.card = indexes.card := by
    rw [← hindex, Finset.card_image_of_injective _ Fin.val_injective]
  change s.card = 0 ∨ s.card = d
  rw [hcard]
  have h₀ : Disjoint (Finset.Ico 0 3) (Finset.Ico 4 (d + 1)) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_Ico]
    omega
  have h₃ : Disjoint ({3} : Finset ℕ) (Finset.Ico (3 * d + 1) (4 * d)) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_singleton, Finset.mem_Ico]
    omega
  have h₀card : (Finset.Ico 0 3 ∪ Finset.Ico 4 (d + 1)).card = d := by
    rw [Finset.card_union_of_disjoint h₀]
    simp only [Nat.card_Ico]
    omega
  have h₃card : (({3} : Finset ℕ) ∪ Finset.Ico (3 * d + 1) (4 * d)).card = d := by
    rw [Finset.card_union_of_disjoint h₃]
    simp only [Finset.card_singleton, Nat.card_Ico]
    omega
  dsimp only [indexes]
  split_ifs <;> first
    | exact Or.inr h₀card
    | exact Or.inr h₃card
    | exact Or.inl Finset.card_empty
    | simp only [Nat.card_Ico]; omega

theorem arities :
    WellFormed binaryParents 2 ∧ ∀ d ≥ 3, WellFormed (regularParents d) d := by
  refine ⟨by unfold WellFormed; decide, fun d hd => ⟨?_, regular_children d hd⟩⟩
  intro e
  have he := e.isLt
  rw [regularParent_val d hd e]
  simp only [Fin.val_succ, regularParentIndex]
  split_ifs <;> omega

end RegularCubic
