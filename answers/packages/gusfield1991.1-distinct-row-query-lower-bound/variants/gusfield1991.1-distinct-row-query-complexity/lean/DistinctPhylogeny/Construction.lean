module

public import DistinctPhylogeny.Query

@[expose] public section

namespace DistinctPhylogeny

theorem cut_lt {k e : ℕ} (c : Cols k e) : cut c < k + 2 := by
  cases c with
  | inl j => exact j.isLt
  | inr j => simp [cut]

theorem flip_other_column {R C : Type*} [DecidableEq R] [DecidableEq C]
    (M : Data R C) (c d : C) (r s : R) (h : d ≠ c) :
    flip M (c, r) d s = M d s := by
  simp [flip, Prod.mk.injEq, h]

theorem flip_other_row {R C : Type*} [DecidableEq R] [DecidableEq C]
    (M : Data R C) (c d : C) (r s : R) (h : s ≠ r) :
    flip M (c, r) d s = M d s := by
  simp [flip, Prod.mk.injEq, h]

theorem staircase_compatible (k e : ℕ) : Compatible (staircase k e) := by
  intro c d
  rcases le_total (cut c) (cut d) with h | h
  · left
    intro r hr
    simp only [mem_support, staircase, decide_eq_true_eq] at hr ⊢
    omega
  · right; left
    intro r hr
    simp only [mem_support, staircase, decide_eq_true_eq] at hr ⊢
    omega

theorem staircase_separates {k e : ℕ} (a b : Rows k) (hab : a.val < b.val) :
    ∃ c : Cols k e, staircase k e c a = true ∧ staircase k e c b = false := by
  let j : Fin (k + 2) := ⟨a.val, by have := b.isLt; omega⟩
  refine ⟨Sum.inl j, ?_, ?_⟩
  · simp [staircase, cut, j]
  · simp [staircase, cut, j, Nat.not_le_of_lt hab]

theorem staircase_distinct (k e : ℕ) : DistinctRows (staircase k e) := by
  intro a b h
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨c, hc, hd⟩ := staircase_separates (e := e) a b hab
    have := congrFun h c
    simp [hc, hd] at this
  · obtain ⟨c, hc, hd⟩ := staircase_separates (e := e) b a hba
    have := congrFun h c
    simp [hc, hd] at this

theorem flipped_separates {k e : ℕ} (c : Cols k e) (r a b : Rows k)
    (hr0 : r.val ≠ cut c) (hr1 : r.val ≠ cut c + 1) (hab : a.val < b.val) :
    ∃ d, flip (staircase k e) (c, r) d a = true ∧
      flip (staircase k e) (c, r) d b = false := by
  let j : Fin (k + 2) := ⟨a.val, by have := b.isLt; omega⟩
  let d : Cols k e := Sum.inl j
  by_cases hdc : d = c
  · have hcut : cut c = a.val := by rw [← hdc]; rfl
    have har : a ≠ r := by intro h; subst a; exact hr0 hcut.symm
    by_cases hbr : b = r
    · have hab' : a.val + 1 < b.val := by
        have hbrv := congrArg Fin.val hbr
        omega
      let j' : Fin (k + 2) := ⟨a.val + 1, by have := b.isLt; omega⟩
      let d' : Cols k e := Sum.inl j'
      have hne : d' ≠ c := by
        intro h
        have hh := congrArg cut h
        change a.val + 1 = cut c at hh
        omega
      refine ⟨d', ?_, ?_⟩
      · rw [flip_other_column _ _ _ _ _ hne]
        simp [staircase, d', cut, j']
      · rw [flip_other_column _ _ _ _ _ hne]
        simp [staircase, d', cut, j', Nat.not_le_of_lt hab']
    · refine ⟨d, ?_, ?_⟩
      · rw [flip_other_row _ _ _ _ _ har]
        simp [staircase, d, cut, j]
      · rw [flip_other_row _ _ _ _ _ hbr]
        simp [staircase, d, cut, j, Nat.not_le_of_lt hab]
  · refine ⟨d, ?_, ?_⟩
    · rw [flip_other_column _ _ _ _ _ hdc]
      simp [staircase, d, cut, j]
    · rw [flip_other_column _ _ _ _ _ hdc]
      simp [staircase, d, cut, j, Nat.not_le_of_lt hab]

theorem critical_flip_distinct {k e : ℕ} (p : Cols k e × Rows k)
    (hp : Critical p) : DistinctRows (flip (staircase k e) p) := by
  have hr0 : p.2.val ≠ cut p.1 := by rcases hp with h | h <;> omega
  have hr1 : p.2.val ≠ cut p.1 + 1 := by rcases hp with h | h <;> omega
  intro a b h
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨c, hc, hd⟩ := flipped_separates p.1 p.2 a b hr0 hr1 hab
    have := congrFun h c
    simp [hc, hd] at this
  · obtain ⟨c, hc, hd⟩ := flipped_separates p.1 p.2 b a hr0 hr1 hba
    have := congrFun h c
    simp [hc, hd] at this

theorem critical_flip_incompatible {k e : ℕ} (p : Cols k e × Rows k)
    (hp : Critical p) : ¬Compatible (flip (staircase k e) p) := by
  rcases p with ⟨c, r⟩
  change (2 ≤ cut c ∧ r.val < cut c) ∨ cut c + 1 < r.val at hp
  have hbound := cut_lt c
  rcases hp with ⟨ht, hr⟩ | hr
  · let j : Fin (k + 2) := ⟨cut c - 1, by omega⟩
    let d : Cols k e := Sum.inl j
    have hdc : d ≠ c := by
      intro h
      have hh := congrArg cut h
      change cut c - 1 = cut c at hh
      omega
    have hcutd : cut d = cut c - 1 := rfl
    let y : Rows k := ⟨cut c, by omega⟩
    let x : Rows k := ⟨if r.val = 0 then 1 else 0, by split <;> omega⟩
    have hx : x.val < cut c := by dsimp [x]; split <;> omega
    have hxr : x ≠ r := by
      intro h
      have hh := congrArg Fin.val h
      dsimp [x] at hh
      split at hh <;> omega
    have hyr : y ≠ r := by intro h; have := congrArg Fin.val h; dsimp [y] at this; omega
    apply incompatible_of_witness (flip (staircase k e) (c, r)) c d x y r
    · rw [flip_other_row _ _ _ _ _ hxr]
      simp only [staircase, decide_eq_true_eq]; omega
    · rw [flip_other_column _ _ _ _ _ hdc]
      simp only [staircase, hcutd, decide_eq_true_eq]; omega
    · rw [flip_other_row _ _ _ _ _ hyr]
      simp [staircase, y]
    · rw [flip_other_column _ _ _ _ _ hdc]
      simp only [staircase, hcutd, y, decide_eq_false_iff_not]; omega
    · have hrc : r.val ≤ cut c := by omega
      simp [flip, staircase, hrc]
    · rw [flip_other_column _ _ _ _ _ hdc]
      simp only [staircase, hcutd, decide_eq_true_eq]; omega
  · let j : Fin (k + 2) := ⟨cut c + 1, by have := r.isLt; omega⟩
    let d : Cols k e := Sum.inl j
    have hdc : d ≠ c := by
      intro h
      have hh := congrArg cut h
      change cut c + 1 = cut c at hh
      omega
    have hcutd : cut d = cut c + 1 := rfl
    let x : Rows k := ⟨0, by omega⟩
    let z : Rows k := ⟨cut c + 1, by omega⟩
    have hxr : x ≠ r := by intro h; have := congrArg Fin.val h; dsimp [x] at this; omega
    have hzr : z ≠ r := by intro h; have := congrArg Fin.val h; dsimp [z] at this; omega
    apply incompatible_of_witness (flip (staircase k e) (c, r)) c d x r z
    · rw [flip_other_row _ _ _ _ _ hxr]
      simp [staircase, x]
    · rw [flip_other_column _ _ _ _ _ hdc]
      simp [staircase, x]
    · have hrc : ¬r.val ≤ cut c := by omega
      simp [flip, staircase, hrc]
    · rw [flip_other_column _ _ _ _ _ hdc]
      simp only [staircase, hcutd, decide_eq_false_iff_not]; omega
    · rw [flip_other_row _ _ _ _ _ hzr]
      simp [staircase, z]
    · rw [flip_other_column _ _ _ _ _ hdc]
      simp [staircase, hcutd, z]

end DistinctPhylogeny
