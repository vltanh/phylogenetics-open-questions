import MTP2Information.Law

noncomputable section
open scoped BigOperators
namespace MTP2Information

private lemma sum_two {A : Type*} [Fintype A] [DecidableEq A]
    {a b : A} (hab : a ≠ b) (f : A → ℝ)
    (hz : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x, f x = f a + f b := by
  have hs : (∑ x ∈ ({a, b} : Finset A), f x) = ∑ x, f x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hx' : x ≠ a ∧ x ≠ b := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hx
    exact hz x hx'.1 hx'.2
  simpa [hab] using hs.symm

lemma atom_at_const (m : ℕ) (b : Bit) :
    atom m b (const m b) = 1 / denom m := by
  simp [atom]
  ring

lemma atom_at_different_const {m : ℕ} (hm : 0 < m) {a b : Bit} (hab : a ≠ b) :
    atom m a (const m b) = 1 / (2 * denom m) := by
  have hc : const m b ≠ const m a := const_ne hm (Ne.symm hab)
  simp [atom, hc]

lemma atom_column_const {m : ℕ} (hm : 0 < m) (b : Bit) :
    col (atom m) (const m b) = 3 / (2 * denom m) := by
  have hc : const m (0 : Bit) ≠ const m 1 := const_ne hm (by decide)
  fin_cases b <;>
    simp [col, atom, Fin.sum_univ_succ, hc, Ne.symm hc] <;> ring

lemma atom_column_other (m : ℕ) (w : Word m)
    (h0 : w ≠ const m 0) (h1 : w ≠ const m 1) :
    col (atom m) w = 1 / denom m := by
  simp [col, atom, Fin.sum_univ_succ, h0, h1]
  ring

private lemma ratio_same {D : ℝ} (hD : D ≠ 0) :
    (1 / D) / ((1 / 2) * (3 / (2 * D))) = (4 / 3 : ℝ) := by
  field_simp [hD]
  <;> ring

private lemma ratio_other {D : ℝ} (hD : D ≠ 0) :
    (1 / (2 * D)) / ((1 / 2) * (3 / (2 * D))) = (2 / 3 : ℝ) := by
  field_simp [hD]
  <;> ring

private lemma ratio_independent {D : ℝ} (hD : D ≠ 0) :
    (1 / (2 * D)) / ((1 / 2) * (1 / D)) = (1 : ℝ) := by
  field_simp [hD]

lemma constant_log_identity :
    informationConstant = 2 * Real.log (4 / 3 : ℝ) + Real.log (2 / 3 : ℝ) := by
  have h : (32 / 27 : ℝ) = (4 / 3) ^ 2 * (2 / 3) := by norm_num
  rw [informationConstant, h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num

/-- The full information sum, derived from the probability table. -/
lemma jointInfo_formula {m : ℕ} (hm : 0 < m) :
    jointInfo m = informationConstant / denom m := by
  classical
  let term (w : Word m) := ∑ b : Bit,
    atom m b w * Real.log (atom m b w / (row (atom m) b * col (atom m) w))
  have hc : const m (0 : Bit) ≠ const m 1 := const_ne hm (by decide)
  have hd : denom m ≠ 0 := ne_of_gt (denom_pos m)
  have hz (w : Word m) (h0 : w ≠ const m 0) (h1 : w ≠ const m 1) : term w = 0 := by
    dsimp [term]
    simp only [atom_row, atom_column_other m w h0 h1]
    have ha (b : Bit) : atom m b w = 1 / (2 * denom m) := by
      fin_cases b <;> simp [atom, h0, h1]
    simp only [ha, ratio_independent hd, Real.log_one, mul_zero, Finset.sum_const_zero]
  have ht (c : Bit) : term (const m c) =
      (1 / denom m) * Real.log (4 / 3 : ℝ) +
      (1 / (2 * denom m)) * Real.log (2 / 3 : ℝ) := by
    have hcases : c = 0 ∨ c = 1 := by fin_cases c <;> decide
    rcases hcases with rfl | rfl
    · simp only [term, Fin.sum_univ_two,
        atom_row, atom_column_const hm, atom_at_const,
        atom_at_different_const hm (by decide : (1 : Bit) ≠ 0)]
      rw [ratio_same hd, ratio_other hd]
    · simp only [term, Fin.sum_univ_two,
        atom_row, atom_column_const hm, atom_at_const,
        atom_at_different_const hm (by decide : (0 : Bit) ≠ 1)]
      rw [ratio_same hd, ratio_other hd]
      ring
  have hj : jointInfo m = ∑ w, term w := by
    unfold jointInfo information
    rw [Finset.sum_comm]
  rw [hj, sum_two hc term hz, ht, ht, constant_log_identity]
  ring

/-- The genuine marginal table. No distributional assumption is supplied. -/
lemma single_formula (m : ℕ) (a b : Bit) :
    single m a b = (2 ^ m + if b = a then 1 else 0) / (2 * denom (m + 1)) := by
  classical
  unfold single atom
  simp only [cons_eq_const, ← Finset.sum_div]
  by_cases h : b = a
  · simp [h, Finset.sum_add_distrib, Word, Fintype.card_fun]
  · simp [h, Word, Fintype.card_fun]

/-- Reindexing words by the chosen coordinate proves that every actual
coordinate marginal equals the computed table. -/
lemma coordinateSingle_eq (m : ℕ) (j : Fin (m + 1)) (a b : Bit) :
    coordinateSingle m j a b = single m a b := by
  classical
  let f (w : Word (m + 1)) := if w j = b then atom (m + 1) a w else 0
  let e := Fin.insertNthEquiv (fun _ : Fin (m + 1) => Bit) j
  have hs := e.sum_comp f
  have hi (c : Bit) (w : Word m) :
      Fin.insertNth j c w = const (m + 1) a ↔ c = a ∧ w = const m a := by
    rw [Fin.insertNth_eq_iff]
    rfl
  have ha (c : Bit) (w : Word m) :
      atom (m + 1) a (Fin.insertNth j c w) = atom (m + 1) a (Fin.cons c w) := by
    simp only [atom, hi, cons_eq_const]
  change (∑ w, f w) = single m a b
  rw [← hs, Fintype.sum_prod_type]
  simp [e, f, Fin.insertNthEquiv_apply, ha, Finset.sum_ite_irrel, single]

lemma allSinglesInfo_formula (m : ℕ) :
    allSinglesInfo m = (m + 1 : ℝ) * singleInfo m := by
  have h (j : Fin (m + 1)) : coordinateSingle m j = single m := by
    funext a b
    exact coordinateSingle_eq m j a b
  simp [allSinglesInfo, h, singleInfo]

lemma single_binary_table (m : ℕ) (a b : Bit) :
    single m a b = if a = b then (1 + 1 / denom (m + 1)) / 4
      else (1 - 1 / denom (m + 1)) / 4 := by
  rw [single_formula]
  have hd : denom (m + 1) ≠ 0 := ne_of_gt (denom_pos _)
  by_cases h : a = b
  · simp only [h, ↓reduceIte]
    unfold denom at *
    rw [pow_succ] at *
    field_simp
    <;> ring
  · simp only [h, Ne.symm h, if_false]
    unfold denom at *
    rw [pow_succ] at *
    field_simp
    <;> ring

lemma single_row (m : ℕ) (a : Bit) : row (single m) a = 1 / 2 := by
  fin_cases a <;> simp [row, single_binary_table, Fin.sum_univ_succ] <;> ring

lemma single_col (m : ℕ) (b : Bit) : col (single m) b = 1 / 2 := by
  fin_cases b <;> simp [col, single_binary_table, Fin.sum_univ_succ] <;> ring

lemma singleInfo_formula (m : ℕ) :
    singleInfo m = binaryInfo (1 / denom (m + 1)) := by
  unfold singleInfo information
  simp only [single_row, single_col]
  norm_num [single_binary_table, binaryInfo, Fin.sum_univ_succ]
  <;> ring

lemma binaryInfo_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < binaryInfo t := by
  have hp := Real.self_sub_one_lt_mul_log (x := 1 + t) (by linarith) (by linarith)
  have hm := Real.self_sub_one_le_mul_log (x := 1 - t) (by linarith)
  unfold binaryInfo
  nlinarith

lemma binaryInfo_le_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : binaryInfo t ≤ t ^ 2 := by
  have hp := Real.log_le_sub_one_of_pos (x := 1 + t) (by linarith)
  have hm := Real.log_le_sub_one_of_pos (x := 1 - t) (by linarith)
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ (1 + t) / 2 by linarith)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (1 - t) / 2 by linarith)
  unfold binaryInfo
  nlinarith

lemma informationConstant_lower : (5 / 32 : ℝ) ≤ informationConstant := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (32 / 27 : ℝ)) (by norm_num)
  norm_num [informationConstant] at *
  exact h

lemma singleInfo_pos (m : ℕ) : 0 < singleInfo m := by
  rw [singleInfo_formula]
  apply binaryInfo_pos
  · exact one_div_pos.mpr (denom_pos _)
  · exact (div_lt_one (denom_pos _)).mpr (denom_succ_gt_one m)

lemma singleInfo_upper (m : ℕ) : singleInfo m ≤ 1 / denom (m + 1) ^ 2 := by
  rw [singleInfo_formula]
  have h := binaryInfo_le_sq (t := 1 / denom (m + 1))
    (one_div_nonneg.mpr (denom_pos _).le) ((div_lt_one (denom_pos _)).mpr (denom_succ_gt_one m))
  simpa only [div_pow, one_pow] using h

end MTP2Information
