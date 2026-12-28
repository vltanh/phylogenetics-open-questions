module

public import DistinctPhylogeny.Construction

@[expose] public section

namespace DistinctPhylogeny

def criticalRows {k e : ℕ} (c : Cols k e) : Finset (Rows k) :=
  Finset.univ.filter (fun r => Critical (c, r))

def forbiddenRows {k e : ℕ} (c : Cols k e) : Finset (Rows k) :=
  let a : Rows k := ⟨cut c, Nat.lt_trans (cut_lt c) (by omega)⟩
  let b : Rows k := ⟨cut c + 1, by have := cut_lt c; omega⟩
  if cut c = 1 then insert ⟨0, by omega⟩ {a, b} else {a, b}

theorem criticalRows_eq_complement {k e : ℕ} (c : Cols k e) :
    criticalRows c = Finset.univ \ forbiddenRows c := by
  ext r
  simp only [criticalRows, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : cut c = 1
  · simp only [forbiddenRows, h, ↓reduceIte, Critical,
      Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  · simp only [forbiddenRows, h, ↓reduceIte, Critical,
      Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

theorem forbiddenRows_card {k e : ℕ} (c : Cols k e) :
    (forbiddenRows c).card = if cut c = 1 then 3 else 2 := by
  have hab : (⟨cut c, Nat.lt_trans (cut_lt c) (by omega)⟩ : Rows k) ≠
      ⟨cut c + 1, by have := cut_lt c; omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  by_cases h : cut c = 1
  · simp [forbiddenRows, h, Fin.ext_iff]
  · simp [forbiddenRows, h, hab]

def exceptionalColumn (k e : ℕ) : Cols k e := Sum.inl ⟨1, by omega⟩

theorem cut_eq_one_iff {k e : ℕ} (c : Cols k e) :
    cut c = 1 ↔ c = exceptionalColumn k e := by
  cases c with
  | inl j => simp [cut, exceptionalColumn, Fin.ext_iff]
  | inr j => simp [cut, exceptionalColumn]

theorem criticalRows_count {k e : ℕ} (c : Cols k e) :
    (criticalRows c).card + (if c = exceptionalColumn k e then 1 else 0) = k + 1 := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (forbiddenRows c))
  rw [← criticalRows_eq_complement c, forbiddenRows_card] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  simp only [cut_eq_one_iff] at h
  split_ifs at h ⊢ <;> omega

theorem criticalCells_card_as_sum (k e : ℕ) :
    (criticalCells k e).card = ∑ c : Cols k e, (criticalRows c).card := by
  simp only [criticalCells, criticalRows, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type]

theorem criticalCells_count (k e : ℕ) :
    (criticalCells k e).card + 1 = (k + 2 + e) * (k + 1) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun (c : Cols k e) _ => criticalRows_count c)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    Nat.nsmul_eq_mul] at h
  rw [← criticalCells_card_as_sum] at h
  simpa only [Nat.mul_add, Nat.mul_one] using h

theorem criticalCells_sixth (k e : ℕ) :
    (k + 3) * (k + 2 + e) ≤ 6 * (criticalCells k e).card := by
  have h := criticalCells_count k e
  have hnonneg : 0 ≤ k * (k + 2 + e) := Nat.zero_le _
  have hm : 2 ≤ k + 2 + e := by omega
  have hexpand : (k + 2 + e) * (k + 1) = k * (k + 2 + e) + (k + 2 + e) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (k + 2 + e) k]
  have hexpand' : (k + 3) * (k + 2 + e) = k * (k + 2 + e) + 3 * (k + 2 + e) := by
    rw [Nat.add_mul]
  rw [hexpand] at h
  rw [hexpand']
  omega

end DistinctPhylogeny
