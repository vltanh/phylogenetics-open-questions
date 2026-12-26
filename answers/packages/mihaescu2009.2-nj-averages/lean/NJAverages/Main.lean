module

public import NJAverages.Defs

@[expose] public section

open scoped BigOperators
open Finset NJAverages

namespace NJAveragesChallenge

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {L : Type*} [Fintype L]

private theorem row_decomposition (f : V → ℝ) (excluded : Finset V) :
    (∑ x ∈ univ \ excluded, f x) + (∑ x ∈ excluded, f x) = ∑ x, f x :=
  sum_sdiff (subset_univ excluded)

private theorem outside_card (excluded : Finset V) :
    ((univ \ excluded).card : ℝ) = (Fintype.card V : ℝ) - (excluded.card : ℝ) := by
  rw [card_sdiff_of_subset (subset_univ excluded), Nat.cast_sub]
  · rfl
  · exact card_le_card (subset_univ excluded)

private theorem shift_row (d : V → V → ℝ) (s : V → ℝ) (i : V) :
    (∑ x, shift d s i x) =
      (∑ x, d i x) + ((Fintype.card V : ℝ) - 2) * s i + ∑ x, s x := by
  have hterm : ∀ x : V, x ∈ univ \ ({i} : Finset V) →
      shift d s i x = d i x + s i + s x := by
    intro x hx
    have hxi : x ≠ i := by simpa using (mem_sdiff.mp hx).2
    simp [shift, Ne.symm hxi]
  have hs := row_decomposition (shift d s i) {i}
  rw [sum_congr rfl hterm] at hs
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_singleton] at hs
  rw [show shift d s i i = d i i by simp [shift]] at hs
  rw [outside_card] at hs
  simp only [card_singleton, Nat.cast_one] at hs
  have hd := row_decomposition (d i) {i}
  have hf := row_decomposition s {i}
  simp only [sum_singleton] at hd hf
  linarith

theorem pendant_shift_q (d : V → V → ℝ) (s : V → ℝ) (i j : V)
    (hij : i ≠ j) :
    qScore (shift d s) i j = qScore d i j - 2 * ∑ x : V, s x := by
  unfold qScore
  rw [shift_row, shift_row, show shift d s i j = d i j + s i + s j by simp [shift, hij]]
  ring

theorem shared_q_comparison (d : V → V → ℝ) (hd : isDissimilarity d)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    qScore d a c - qScore d a b = sharedMargin d a b c := by
  have hc := row_decomposition (d c) {a, b, c}
  have hb := row_decomposition (d b) {a, b, c}
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    simp [card_insert_of_notMem, hab, hac, hbc]
  have ha' : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hb' : b ∉ ({c} : Finset V) := by simpa using hbc
  simp only [sum_insert ha', sum_insert hb', sum_singleton, hd.2, hd.1 c a,
    hd.1 c b, hd.1 b a, zero_add, add_zero] at hc hb
  unfold qScore sharedMargin
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [outside_card, hcard]
  norm_num only [Nat.cast_ofNat]
  linarith

theorem disjoint_q_comparison (d : V → V → ℝ) (hd : isDissimilarity d)
    (a b i j : V) (hab : a ≠ b) (hai : a ≠ i) (haj : a ≠ j)
    (hbi : b ≠ i) (hbj : b ≠ j) (hij : i ≠ j) :
    qScore d i j - qScore d a b = disjointMargin d a b i j := by
  have ha := row_decomposition (d a) {a, b, i, j}
  have hb := row_decomposition (d b) {a, b, i, j}
  have hi := row_decomposition (d i) {a, b, i, j}
  have hj := row_decomposition (d j) {a, b, i, j}
  have hcard : ({a, b, i, j} : Finset V).card = 4 := by
    simp [card_insert_of_notMem, hab, hai, haj, hbi, hbj, hij]
  have ha' : a ∉ ({b, i, j} : Finset V) := by simp [hab, hai, haj]
  have hb' : b ∉ ({i, j} : Finset V) := by simp [hbi, hbj]
  have hi' : i ∉ ({j} : Finset V) := by simpa using hij
  simp only [sum_insert ha', sum_insert hb', sum_insert hi', sum_singleton, hd.2,
    hd.1 b a, hd.1 i a, hd.1 j a, hd.1 i b, hd.1 j b, hd.1 j i,
    zero_add, add_zero] at ha hb hi hj
  unfold qScore disjointMargin
  simp only [sum_sub_distrib, sum_add_distrib]
  linarith

omit [Fintype V] in
private theorem abs_averaged_le (e : L → L → ℝ) (w : V → L → ℝ)
    (hw : ∀ A a, 0 ≤ w A a) (A C : V) :
    |averaged e w A C| ≤ ∑ a : L, w A a * ∑ b : L, w C b * |e a b| := by
  unfold averaged
  split
  · simp only [abs_zero]
    exact sum_nonneg fun a _ => mul_nonneg (hw A a)
      (sum_nonneg fun b _ => mul_nonneg (hw C b) (abs_nonneg _))
  · calc
      _ ≤ ∑ a : L, |∑ b : L, w A a * w C b * e a b| :=
        abs_sum_le_sum_abs _ _
      _ ≤ _ := sum_le_sum fun a _ => by
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        rw [abs_mul, abs_mul, abs_of_nonneg (hw A a), abs_of_nonneg (hw C b)]
        ring

theorem averaged_row_budget (e : L → L → ℝ) (w : V → L → ℝ) (B : ℝ)
    (hrow : rowBudget e B) (hw : ∀ A a, 0 ≤ w A a)
    (hnorm : ∀ A, ∑ a : L, w A a = 1) (hpartition : ∀ a, ∑ A : V, w A a ≤ 1) :
    rowBudget (averaged e w) B := by
  intro A
  calc
    _ ≤ ∑ C : V, ∑ a : L, w A a * ∑ b : L, w C b * |e a b| :=
      sum_le_sum fun C _ => abs_averaged_le e w hw A C
    _ = ∑ a : L, w A a * ∑ b : L, (∑ C : V, w C b) * |e a b| := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [← mul_sum, sum_comm]
      congr 1
      simp only [sum_mul]
    _ ≤ ∑ a : L, w A a * B := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hw A a)
      refine (sum_le_sum fun b _ => ?_).trans (hrow a)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hpartition b) (abs_nonneg (e a b))
    _ = B := by rw [← sum_mul, hnorm A, one_mul]

omit [Fintype V] in
theorem averaged_half_weight (e : L → L → ℝ) (w : V → L → ℝ) (B : ℝ)
    (hrow : rowBudget e B) (hw : ∀ A a, 0 ≤ w A a)
    (hnorm : ∀ A, ∑ a : L, w A a = 1)
    (A C : V) (hhalf : ∀ a, w C a ≤ 1 / 2) :
    |averaged e w A C| ≤ B / 2 := by
  refine (abs_averaged_le e w hw A C).trans ?_
  calc
    _ ≤ ∑ a : L, w A a * (B / 2) := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hw A a)
      calc
        _ ≤ ∑ b : L, (1 / 2 : ℝ) * |e a b| :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hhalf b) (abs_nonneg (e a b))
        _ = (1 / 2 : ℝ) * ∑ b : L, |e a b| := (mul_sum _ _ _).symm
        _ ≤ B / 2 := by linarith [hrow a]
    _ = B / 2 := by rw [← sum_mul, hnorm A, one_mul]

omit [Fintype V] in
theorem one_outlier_averaged [DecidableEq L] (e : L → L → ℝ) (w : V → L → ℝ)
    (u v : L) (H : ℝ) (huv : u ≠ v) (he : supportAt e u v H)
    (A C : V) (hAC : A ≠ C) :
    averaged e w A C = H * (w A u * w C v + w A v * w C u) := by
  simp only [averaged, ite_eq_right hAC]
  have hterm (a b : L) :
      w A a * w C b * e a b =
        (if a = u then (if b = v then w A a * w C b * H else 0) else 0) +
        (if a = v then (if b = u then w A a * w C b * H else 0) else 0) := by
    rw [he a b]
    by_cases hau : a = u
    · by_cases hbv : b = v <;> simp [hau, huv, hbv]
    · by_cases hav : a = v
      · by_cases hbu : b = u <;> simp [hav, huv.symm, hbu]
      · simp [hau, hav]
  have hinner (a x y : L) :
      (∑ b : L, if a = x then (if b = y then w A a * w C b * H else 0) else 0) =
      if a = x then w A a * w C y * H else 0 := by
    by_cases h : a = x <;> simp [h, sum_ite_eq']
  simp only [hterm, sum_add_distrib, hinner, sum_ite_eq', mem_univ, ite_true]
  ring

omit [DecidableEq V] in
private theorem restricted_row_bound (e : V → V → ℝ) (B : ℝ)
    (hrow : rowBudget e B) (i : V) (spectators : Finset V) :
    (∑ x ∈ spectators, e i x) ≤ B :=
  calc
    _ ≤ ∑ x ∈ spectators, |e i x| := sum_le_sum fun _ _ => le_abs_self _
    _ ≤ ∑ x, |e i x| := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
      abs_nonneg (e i x)
    _ ≤ B := hrow i

theorem positive_shared_margin (e : V → V → ℝ) (B : ℝ)
    (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : rowBudget e B) (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcherry : e a b ≤ B / 2) :
    -sharedMargin e a b c ≤ ((Fintype.card V : ℝ) - 3) * (B / 2) + B := by
  let spectators := univ \ ({a, b, c} : Finset V)
  have hcard : (spectators.card : ℝ) = (Fintype.card V : ℝ) - 3 := by
    dsimp [spectators]
    rw [outside_card]
    simp [card_insert_of_notMem, hab, hac, hbc]
  have hc := restricted_row_bound e B hrow c spectators
  have hb : 0 ≤ ∑ x ∈ spectators, e b x := sum_nonneg fun x _ => hnonneg b x
  have hleft := mul_nonneg (Nat.cast_nonneg (α := ℝ) spectators.card) (hnonneg a c)
  have hright := mul_le_mul_of_nonneg_left hcherry (Nat.cast_nonneg (α := ℝ) spectators.card)
  change -(∑ x ∈ spectators, (e a c + e b x - e a b - e c x)) ≤ _
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [← hcard]
  linarith

theorem positive_disjoint_margin (e : V → V → ℝ) (B : ℝ)
    (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : rowBudget e B) (a b i j : V)
    (hab : a ≠ b) (hai : a ≠ i) (haj : a ≠ j)
    (hbi : b ≠ i) (hbj : b ≠ j) (hij : i ≠ j) (hcherry : e a b ≤ B / 2) :
    -disjointMargin e a b i j ≤ (Fintype.card V : ℝ) * B / 2 := by
  let spectators := univ \ ({a, b, i, j} : Finset V)
  have hcard : (spectators.card : ℝ) = (Fintype.card V : ℝ) - 4 := by
    dsimp [spectators]
    rw [outside_card]
    simp [card_insert_of_notMem, hab, hai, haj, hbi, hbj, hij]
  have hi := restricted_row_bound e B hrow i spectators
  have hj := restricted_row_bound e B hrow j spectators
  have ha : 0 ≤ ∑ x ∈ spectators, e a x := sum_nonneg fun x _ => hnonneg a x
  have hb : 0 ≤ ∑ x ∈ spectators, e b x := sum_nonneg fun x _ => hnonneg b x
  have hleft := mul_nonneg (Nat.cast_nonneg (α := ℝ) spectators.card) (hnonneg i j)
  have hright := mul_le_mul_of_nonneg_left hcherry (Nat.cast_nonneg (α := ℝ) spectators.card)
  change -(((Fintype.card V : ℝ) - 4) * (e i j - e a b) +
    ∑ x ∈ spectators, (e a x + e b x - e i x - e j x)) ≤ _
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [← hcard]
  have hbudget : (Fintype.card V : ℝ) * B / 2 = (spectators.card : ℝ) * (B / 2) + 2 * B := by
    rw [hcard]
    ring
  rw [hbudget]
  linarith only [hi, hj, ha, hb, hleft, hright]

/-- One NJ step with the shared and disjoint tree-metric witnesses of Section 3. -/
theorem positive_row_budget_step (d e : V → V → ℝ) (cherry : V → V → Prop)
    (B μ : ℝ) (hμ : 0 < μ) (hB : B < 2 * μ) (hm : 5 ≤ Fintype.card V)
    (hd : isDissimilarity d) (he : isDissimilarity e)
    (hnonneg : ∀ i j, 0 ≤ e i j) (hrow : rowBudget e B)
    (hcherry : ∀ a b, cherry a b → e a b ≤ B / 2)
    (hwitness : ∀ i j, i ≠ j → (¬ cherry i j) →
      (∃ a, a ≠ i ∧ a ≠ j ∧
        ((cherry i a ∧ 2 * ((Fintype.card V : ℝ) - 3) * μ ≤ sharedMargin d i a j) ∨
         (cherry j a ∧ 2 * ((Fintype.card V : ℝ) - 3) * μ ≤ sharedMargin d j a i))) ∨
      (6 ≤ Fintype.card V ∧ ∃ a b, cherry a b ∧ a ≠ b ∧
        a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧
        (3 * (Fintype.card V : ℝ) - 10) * μ ≤ disjointMargin d a b i j))
    (i j : V) (hij : i ≠ j) (hmin : ∀ a b, a ≠ b →
      qScore (fun a b => d a b + e a b) i j ≤ qScore (fun a b => d a b + e a b) a b) :
    cherry i j := by
  by_contra hbad
  let m : ℝ := Fintype.card V
  have hm' : 5 ≤ m := by
    dsimp [m]
    exact_mod_cast hm
  have hde : isDissimilarity (fun a b => d a b + e a b) :=
    ⟨fun a b => by
      change d a b + e a b = d b a + e b a
      rw [hd.1 a b, he.1 a b],
      fun a => by simp [hd.2, he.2]⟩
  have shared (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hbound : 2 * (m - 3) * μ ≤ sharedMargin d a b c) (hch : cherry a b) :
      qScore (fun a b => d a b + e a b) a b <
        qScore (fun a b => d a b + e a b) a c := by
    have hs := positive_shared_margin e B hnonneg hrow a b c hab hac hbc (hcherry a b hch)
    have hsum : sharedMargin (fun a b => d a b + e a b) a b c =
        sharedMargin d a b c + sharedMargin e a b c := by
      unfold sharedMargin
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      ring
    have hprod := mul_pos (show 0 < m - 1 by linarith) (sub_pos.mpr hB)
    have hμprod := mul_nonneg (show 0 ≤ m - 5 by linarith) hμ.le
    have hcompare := shared_q_comparison _ hde a b c hab hac hbc
    rw [hsum] at hcompare
    change -sharedMargin e a b c ≤ (m - 3) * (B / 2) + B at hs
    nlinarith only [hs, hcompare, hbound, hprod, hμprod]
  rcases hwitness i j hij hbad with ⟨a, hai, haj, h⟩ | ⟨h6, a, b, hch, hab, hai, haj, hbi, hbj, hbound⟩
  · rcases h with ⟨hch, hbound⟩ | ⟨hch, hbound⟩
    · exact (not_lt_of_ge (hmin i a hai.symm)) (shared i a j hai.symm hij haj hbound hch)
    · have hsym : qScore (fun a b => d a b + e a b) j i =
          qScore (fun a b => d a b + e a b) i j := by
        unfold qScore
        rw [hde.1 j i]
        ring
      have hlt := shared j a i haj.symm hij.symm hai hbound hch
      rw [hsym] at hlt
      exact (not_lt_of_ge (hmin j a haj.symm)) hlt
  · have hsum : disjointMargin (fun a b => d a b + e a b) a b i j =
        disjointMargin d a b i j + disjointMargin e a b i j := by
      unfold disjointMargin
      rw [← add_add_add_comm, ← sum_add_distrib]
      congr 1
      · ring
      · apply sum_congr rfl
        intro x _
        ring
    have hs := positive_disjoint_margin e B hnonneg hrow a b i j hab hai haj hbi hbj hij (hcherry a b hch)
    have hcompare := disjoint_q_comparison _ hde a b i j hab hai haj hbi hbj hij
    rw [hsum] at hcompare
    have h6' : 6 ≤ m := by
      dsimp [m]
      exact_mod_cast h6
    have hprod := mul_pos (show 0 < m by linarith) (sub_pos.mpr hB)
    have hμprod := mul_nonneg (show 0 ≤ 2 * m - 10 by linarith) hμ.le
    change -disjointMargin e a b i j ≤ m * B / 2 at hs
    change (3 * m - 10) * μ ≤ disjointMargin d a b i j at hbound
    nlinarith only [hs, hcompare, hbound, hprod, hμprod, hmin a b hab]

end NJAveragesChallenge
