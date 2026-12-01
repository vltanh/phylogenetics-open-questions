import Recoding.Defs

namespace Recoding
open scoped BigOperators

variable {S C : Type*} [Fintype S] [DecidableEq S] [DecidableEq C]

theorem rankOne_symmetric (x : S → ℝ) (e : ℝ) (i j : S) :
    rankOneQ x e i j = rankOneQ x e j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [rankOneQ, if_neg hij, if_neg (Ne.symm hij), sub_zero]
    ring

theorem rankOne_row_sum (x : S → ℝ) (e : ℝ) (hx : ∑ i, x i = 0) (i : S) :
    ∑ j, rankOneQ x e i j = 0 := by
  simp [rankOneQ, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx]

theorem rankOne_offdiag_positive (x : S → ℝ) (e M : ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ M)
    (hsmall : e * M ^ 2 < 1) (i j : S) (hij : i ≠ j) :
    0 < rankOneQ x e i j := by
  have hp : |x i * x j| ≤ M ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hx i) (hx j) (abs_nonneg _) hM
  have hlo := (abs_le.mp hp).1
  have h := mul_le_mul_of_nonneg_left hlo he
  simp only [rankOneQ, if_neg hij, sub_zero]
  nlinarith

theorem rankOne_rate_matrix (x : S → ℝ) (e M : ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ M)
    (hsmall : e * M ^ 2 < 1) (hzero : ∑ i, x i = 0) :
    IsRateMatrix (rankOneQ x e) := by
  exact ⟨rankOne_row_sum x e hzero,
    rankOne_offdiag_positive x e M he hM hx hsmall⟩

theorem rankOne_entry_error (x : S → ℝ) (e M : ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ M) (i j : S) :
    |rankOneQ x e i j - rankOneQ x 0 i j| ≤ e * M ^ 2 := by
  have hp : |x i * x j| ≤ M ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hx i) (hx j) (abs_nonneg _) hM
  have hr : rankOneQ x e i j - rankOneQ x 0 i j = e * (x i * x j) := by
    unfold rankOneQ; ring
  rw [hr, abs_mul, abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left hp he

theorem blockRate_rankOne (x : S → ℝ) (e : ℝ) (b : S → C) (i : S) (c : C) :
    blockRate (rankOneQ x e) b i c =
      ((Finset.univ.filter (fun k => b k = c)).card : ℝ) +
      e * x i * blockMass x b c -
      if b i = c then (Fintype.card S : ℝ) else 0 := by
  classical
  have hexpand (k : S) :
      (if b k = c then rankOneQ x e i k else 0) =
      (if b k = c then (1 : ℝ) else 0) +
        e * x i * (if b k = c then x k else 0) -
        (if i = k then (if b i = c then (Fintype.card S : ℝ) else 0) else 0) := by
    by_cases hik : i = k
    · subst k; by_cases hbc : b i = c <;> simp [rankOneQ, hbc]
    · by_cases hbc : b k = c <;> simp [rankOneQ, hik, hbc]
  simp_rw [blockRate, hexpand]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, blockMass]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : b k = c <;> simp [hk]

theorem blockRate_difference (x : S → ℝ) (e : ℝ) (b : S → C)
    (i j : S) (hij : b i = b j) (c : C) :
    blockRate (rankOneQ x e) b i c - blockRate (rankOneQ x e) b j c =
      e * (x i - x j) * blockMass x b c := by
  rw [blockRate_rankOne, blockRate_rankOne, hij]
  ring

/-- The complete partition classification, without a restriction on the number of blocks. -/
theorem rankOne_lumpability_iff (x : S → ℝ) (e : ℝ) (he : e ≠ 0) (b : S → C) :
    Lumpable (rankOneQ x e) b ↔ BlockZero x b ∨ ConstantOnBlocks x b := by
  constructor
  · intro h
    by_cases hc : ConstantOnBlocks x b
    · exact Or.inr hc
    · left
      unfold ConstantOnBlocks at hc
      push_neg at hc
      obtain ⟨i, j, hij, hxij⟩ := hc
      intro c
      have hd := blockRate_difference x e b i j hij c
      rw [h i j hij c, sub_self] at hd
      have hp : e * (x i - x j) ≠ 0 := mul_ne_zero he (sub_ne_zero.mpr hxij)
      exact (mul_eq_zero.mp hd.symm).resolve_left hp
  · rintro (hz | hc) i j hij c
    · have hd := blockRate_difference x e b i j hij c
      rw [hz c, mul_zero] at hd
      exact sub_eq_zero.mp hd
    · have hd := blockRate_difference x e b i j hij c
      rw [hc i j hij, sub_self, mul_zero, zero_mul] at hd
      exact sub_eq_zero.mp hd

theorem three_values_not_binary_constant (x : S → ℝ) (hx : ThreeValues x)
    (b : S → Bool) : ¬ConstantOnBlocks x b := by
  rintro hc
  obtain ⟨i, j, k, hij, hik, hjk⟩ := hx
  cases hi : b i <;> cases hj : b j <;> cases hk : b k
  all_goals first
    | exact hij (hc i j (hi.trans hj.symm))
    | exact hik (hc i k (hi.trans hk.symm))
    | exact hjk (hc j k (hj.trans hk.symm))

theorem binary_lumpability_iff_zero (x : S → ℝ) (hx : ThreeValues x)
    (e : ℝ) (he : e ≠ 0) (b : S → Bool) :
    Lumpable (rankOneQ x e) b ↔ BlockZero x b := by
  rw [rankOne_lumpability_iff x e he b]
  exact or_iff_left (three_values_not_binary_constant x hx b)

theorem augmented_total (a : S → ℝ) (B : ℝ) : ∑ s, augmented a B s = 0 := by
  simp [augmented, Fintype.sum_sum_type, Fin.sum_univ_three] <;> ring

theorem augmented_three_values (a : S → ℝ) (B : ℝ)
    (hB : 0 < B) (hBA : B < ∑ i, a i) : ThreeValues (augmented a B) := by
  refine ⟨Sum.inr 0, Sum.inr 1, Sum.inr 2, ?_, ?_, ?_⟩
  all_goals simp only [augmented, Fin.isValue, ↓reduceIte] <;> norm_num <;> linarith

theorem augmented_blockMass (a : S → ℝ) (B : ℝ)
    (b : S ⊕ Fin 3 → Bool) (c : Bool) :
    blockMass (augmented a B) b c = sourceMass a b c +
      (if b (Sum.inr 0) = c then (∑ i, a i) + 1 else 0) -
      (if b (Sum.inr 1) = c then B else 0) -
      (if b (Sum.inr 2) = c then 2 * (∑ i, a i) + 1 - B else 0) := by
  norm_num [blockMass, Fintype.sum_sum_type, Fin.sum_univ_three, augmented, sourceMass]
  split_ifs <;> ring

theorem sourceMass_nonnegative (a : S → ℝ) (ha : ∀ i, 0 < a i)
    (b : S ⊕ Fin 3 → Bool) (c : Bool) : 0 ≤ sourceMass a b c := by
  exact Finset.sum_nonneg fun i _ => by
    by_cases hi : b (Sum.inl i) = c <;> simp [hi, (ha i).le]

theorem selected_entry_le (a : S → ℝ) (ha : ∀ i, 0 < a i)
    (b : S ⊕ Fin 3 → Bool) (c : Bool) (i : S) (hi : b (Sum.inl i) = c) :
    a i ≤ sourceMass a b c := by
  have := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => if b (Sum.inl j) = c then a j else 0)
    (fun j _ => by
      by_cases hj : b (Sum.inl j) = c <;> simp [hj, (ha j).le])
    (Finset.mem_univ i)
  simpa [sourceMass, hi] using this

theorem negative_markers_separate (a : S → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hB : 0 < B) (hBA : B < ∑ i, a i)
    (b : S ⊕ Fin 3 → Bool) (hsurj : Function.Surjective b)
    (hz : BlockZero (augmented a B) b) : b (Sum.inr 1) ≠ b (Sum.inr 2) := by
  intro heq
  let c := !(b (Sum.inr 1))
  have hn1 : b (Sum.inr 1) ≠ c := by simp [c]
  have hn2 : b (Sum.inr 2) ≠ c := by simpa [← heq] using hn1
  have hm := hz c
  rw [augmented_blockMass, if_neg hn1, if_neg hn2, sub_zero, sub_zero] at hm
  have hn := sourceMass_nonnegative a ha b c
  obtain ⟨s, hs⟩ := hsurj c
  rcases s with i | k
  · have hle := selected_entry_le a ha b c i hs
    have hp := ha i
    have hmark : 0 ≤ (if b (Sum.inr 0) = c then (∑ i, a i) + 1 else 0) := by
      split_ifs <;> linarith
    linarith
  · fin_cases k
    · change b (Sum.inr 0) = c at hs
      rw [if_pos hs] at hm
      linarith
    · exact hn1 hs
    · exact hn2 hs

theorem zero_recoding_gives_subset (a : S → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hB : 0 < B) (hBA : B < ∑ i, a i)
    (b : S ⊕ Fin 3 → Bool) (hsurj : Function.Surjective b)
    (hz : BlockZero (augmented a B) b) : subsetSum a B := by
  let c := b (Sum.inr 1)
  have hsep := negative_markers_separate a B ha hB hBA b hsurj hz
  have hn2 : b (Sum.inr 2) ≠ c := Ne.symm hsep
  have hm := hz c
  rw [augmented_blockMass, if_pos (show b (Sum.inr 1) = c from rfl),
    if_neg hn2, sub_zero] at hm
  have hn := sourceMass_nonnegative a ha b c
  have hn0 : b (Sum.inr 0) ≠ c := by
    intro h
    rw [if_pos h] at hm
    linarith
  rw [if_neg hn0, add_zero] at hm
  refine ⟨Finset.univ.filter (fun i => b (Sum.inl i) = c), ?_⟩
  simpa [sourceMass, Finset.sum_filter] using (sub_eq_zero.mp hm)

theorem subset_gives_zero_recoding (a : S → ℝ) (B : ℝ)
    (h : subsetSum a B) :
    ∃ b : S ⊕ Fin 3 → Bool, Function.Surjective b ∧ BlockZero (augmented a B) b := by
  obtain ⟨I, hI⟩ := h
  let b : S ⊕ Fin 3 → Bool := fun s => match s with
    | Sum.inl i => if i ∈ I then false else true
    | Sum.inr k => if k = 1 then false else true
  have hfalse : sourceMass a b false = B := by
    have hf : Finset.univ.filter (fun i => b (Sum.inl i) = false) = I := by
      ext i
      by_cases hi : i ∈ I <;> simp [b, hi]
    unfold sourceMass
    rw [← Finset.sum_filter, hf]
    exact hI
  have htotal : sourceMass a b false + sourceMass a b true = ∑ i, a i := by
    unfold sourceMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ I <;> simp [b, hi]
  refine ⟨b, ?_, ?_⟩
  · intro c
    cases c
    · exact ⟨Sum.inr 1, by simp [b]⟩
    · exact ⟨Sum.inr 0, by simp [b]⟩
  · intro c
    cases c
    · rw [augmented_blockMass]
      change sourceMass a b false + 0 - B - 0 = 0
      rw [hfalse]
      ring
    · rw [augmented_blockMass]
      change sourceMass a b true + ((∑ i, a i) + 1) - 0 -
        (2 * (∑ i, a i) + 1 - B) = 0
      linarith

/-- An explicit, unconditional iff reduction with three additional states. -/
theorem subset_sum_binary_reduction (a : S → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hB : 0 < B) (hBA : B < ∑ i, a i)
    (e : ℝ) (he : e ≠ 0) :
    BinaryRecoding (rankOneQ (augmented a B) e) ↔ subsetSum a B := by
  constructor
  · rintro ⟨b, hs, hl⟩
    have hz := (binary_lumpability_iff_zero (augmented a B)
      (augmented_three_values a B hB hBA) e he b).mp hl
    exact zero_recoding_gives_subset a B ha hB hBA b hs hz
  · intro h
    obtain ⟨b, hs, hz⟩ := subset_gives_zero_recoding a B h
    exact ⟨b, hs, (rankOne_lumpability_iff (augmented a B) e he b).mpr (Or.inl hz)⟩

theorem augmented_abs_bound (a : S → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hB : 0 < B) (hBA : B < ∑ i, a i)
    (s : S ⊕ Fin 3) : |augmented a B s| ≤ 2 * (∑ i, a i) + 1 := by
  have hA : 0 < ∑ i, a i := lt_trans hB hBA
  rcases s with i | k
  · have hle : a i ≤ ∑ j, a j :=
      Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i)
    simp only [augmented, abs_of_pos (ha i)]
    linarith
  · fin_cases k
    all_goals norm_num [augmented]
    all_goals apply abs_le.mpr
    all_goals constructor <;> linarith

theorem scaled_rate_and_error (x : S → ℝ) (M η : ℝ)
    (hM : 0 < M) (hη : 0 < η) (hη1 : η < 1)
    (hx : ∀ i, |x i| ≤ M) (hz : ∑ i, x i = 0) :
    IsRateMatrix (rankOneQ x (η / (2 * M ^ 2))) ∧
      ∀ i j, |rankOneQ x (η / (2 * M ^ 2)) i j - rankOneQ x 0 i j| ≤ η / 2 := by
  have he : 0 < η / (2 * M ^ 2) := by positivity
  have hM0 : M ≠ 0 := ne_of_gt hM
  have heq : (η / (2 * M ^ 2)) * M ^ 2 = η / 2 := by field_simp [hM0] <;> ring
  have hsmall : (η / (2 * M ^ 2)) * M ^ 2 < 1 := by rw [heq]; linarith
  refine ⟨rankOne_rate_matrix x _ M he.le hM.le hx hsmall hz, ?_⟩
  intro i j
  simpa only [heq] using rankOne_entry_error x (η / (2 * M ^ 2)) M he.le hM.le hx i j

/-- Full explicit reduction, positivity, and arbitrarily small equal-input distance. -/
theorem positive_close_binary_reduction (a : S → ℝ) (B η : ℝ)
    (ha : ∀ i, 0 < a i) (hB : 0 < B) (hBA : B < ∑ i, a i)
    (hη : 0 < η) (hη1 : η < 1) :
    let H := 2 * (∑ i, a i) + 1
    let e := η / (2 * H ^ 2)
    IsRateMatrix (rankOneQ (augmented a B) e) ∧
      (∀ i j, |rankOneQ (augmented a B) e i j - rankOneQ (augmented a B) 0 i j| ≤ η / 2) ∧
      (BinaryRecoding (rankOneQ (augmented a B) e) ↔ subsetSum a B) := by
  dsimp
  have hH : 0 < 2 * (∑ i, a i) + 1 := by linarith
  have he : η / (2 * (2 * (∑ i, a i) + 1) ^ 2) ≠ 0 :=
    ne_of_gt (div_pos hη (by positivity))
  have hp := scaled_rate_and_error (augmented a B) (2 * (∑ i, a i) + 1) η hH hη hη1
    (augmented_abs_bound a B ha hB hBA) (augmented_total a B)
  exact ⟨hp.1, hp.2, subset_sum_binary_reduction a B ha hB hBA _ he⟩

end Recoding
