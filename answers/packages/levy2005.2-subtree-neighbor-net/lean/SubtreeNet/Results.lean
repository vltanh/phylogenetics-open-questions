import SubtreeNet.Defs

open scoped BigOperators

namespace SubtreeNet

noncomputable section

private def containing {n : ℕ} (H : Side n) (m : ℕ) (i j : Fin n) : Finset (Side n) :=
  (H.powersetCard m).filter (fun R => i ∈ R ∧ j ∈ R)

private theorem card_containing {n m : ℕ} (hm : 2 ≤ m) (H : Side n)
    {i j : Fin n} (hij : i ≠ j) (hi : i ∈ H) (hj : j ∈ H) :
    (containing H m i j).card = Nat.choose (H.card - 2) (m - 2) := by
  let S : Side n := {i, j}
  have hS : S.card = 2 := by simp [S, hij]
  have hSH : S ⊆ H := by simp [S, hi, hj, Finset.insert_subset_iff]
  have h := Finset.card_filter_powersetCard_subset S H m hSH (hS ▸ hm)
  simpa [containing, S, hij, Finset.insert_subset_iff] using h

private theorem side_count {n m : ℕ} (hm : 2 ≤ m) (H : Side n)
    {i j : Fin n} (hij : i ≠ j) :
    ((containing H m i j).card : ℝ) = if i ∈ H ∧ j ∈ H then countSide H.card m else 0 := by
  by_cases h : i ∈ H ∧ j ∈ H
  · have hp : ({i, j} : Side n) ⊆ H := by
      simp [Finset.insert_subset_iff, h.1, h.2]
    have hcard := Finset.card_le_card hp
    have h2 : 2 ≤ H.card := by simpa [hij] using hcard
    simp [h, countSide, h2, card_containing hm H hij h.1 h.2]
  · have he : containing H m i j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro R hR
      rcases Finset.mem_filter.mp hR with ⟨hR, hi, hj⟩
      have sub := (Finset.mem_powersetCard.mp hR).1
      exact h ⟨sub hi, sub hj⟩
    simp [he, h]

private theorem inside_containing {n m : ℕ} (H : Side n) (i j : Fin n) :
    ((containing Finset.univ m i j).filter (fun R => R ⊆ H)) = containing H m i j := by
  ext R
  simp [containing, Finset.mem_powersetCard, and_left_comm, and_comm, and_assoc]

private theorem crossing_complement {n : ℕ} {R A : Side n} (hR : R.Nonempty) :
    crossingIndicator R A =
      (1 - (if R ⊆ A then 1 else 0) - (if R ⊆ opposite A then 1 else 0) : ℝ) := by
  classical
  have hc : crosses R A ↔ ¬ R ⊆ A ∧ ¬ R ⊆ opposite A := by
    rw [crosses, ← Finset.ne_empty_iff_nonempty, ← Finset.ne_empty_iff_nonempty]
    have hd : R ∩ A = ∅ ↔ R ⊆ opposite A := by
      rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
      simp only [opposite, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
    simp only [ne_eq, hd, Finset.sdiff_eq_empty_iff_subset, and_comm]
  by_cases hi : R ⊆ A <;> by_cases ho : R ⊆ opposite A
  · obtain ⟨i, hiR⟩ := hR
    exact False.elim ((Finset.mem_sdiff.mp (ho hiR)).2 (hi hiR))
  all_goals simp [crossingIndicator, hc, hi, ho]

private theorem raw_count {n m : ℕ} (hm : 2 ≤ m) (A : Side n)
    {i j : Fin n} (hij : i ≠ j) :
    project m (fun R => crossingIndicator R A) i j =
      (Nat.choose (n - 2) (m - 2) : ℝ) -
      (if i ∈ A ∧ j ∈ A then countSide A.card m else 0) -
      (if i ∈ opposite A ∧ j ∈ opposite A then countSide (opposite A).card m else 0) := by
  classical
  let F := containing Finset.univ m i j
  have hc : (F.card : ℝ) = (Nat.choose (n - 2) (m - 2) : ℝ) := by
    simp [F, card_containing hm Finset.univ hij (Finset.mem_univ i) (Finset.mem_univ j)]
  rw [project, ite_eq_right hij, ← Finset.sum_filter]
  change (∑ R ∈ F, crossingIndicator R A) = _
  calc
    _ = ∑ R ∈ F, (1 - (if R ⊆ A then 1 else 0) - (if R ⊆ opposite A then 1 else 0) : ℝ) := by
      apply Finset.sum_congr rfl
      intro R hR
      exact crossing_complement ⟨i, (Finset.mem_filter.mp hR).2.1⟩
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hc, F, inside_containing, side_count hm _ hij]

private theorem countSide_nonneg (size m : ℕ) : 0 ≤ countSide size m := by
  unfold countSide
  split <;> positivity

private theorem countSide_le {n size m : ℕ} (h : size ≤ n) :
    countSide size m ≤ (Nat.choose (n - 2) (m - 2) : ℝ) := by
  unfold countSide
  split
  · exact_mod_cast Nat.choose_le_choose (m - 2) (Nat.sub_le_sub_right h 2)
  · positivity

private theorem countSide_pos {size m : ℕ} (hm : 2 ≤ m) :
    0 < countSide size m ↔ m ≤ size := by
  unfold countSide
  by_cases hs : 2 ≤ size
  · rw [ite_eq_left hs]
    constructor
    · intro h
      by_contra hle
      have hdiff : size - 2 < m - 2 := by omega
      rw [Nat.choose_eq_zero_of_lt hdiff] at h
      norm_num at h
    · intro h
      exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right h 2)
  · rw [ite_eq_right hs]
    constructor
    · exact fun h => False.elim (lt_irrefl (0 : ℝ) h)
    · intro h
      omega

private theorem split_visibility {n m : ℕ} (hm : 2 ≤ m) (A : Side n) :
    (0 < coefficient m A ↔ m ≤ A.card ∨ m ≤ (opposite A).card) := by
  have ha := countSide_nonneg A.card m
  have hb := countSide_nonneg (opposite A).card m
  unfold coefficient
  rw [← countSide_pos hm, ← countSide_pos hm]
  constructor
  · intro h
    by_contra contra
    push Not at contra
    linarith [contra.1, contra.2]
  · rintro (h | h) <;> linarith

theorem one_split_projection {n m : ℕ} (hm : 2 ≤ m) (_hmn : m < n)
    (A : Side n) (i j : Fin n) (hij : i ≠ j) :
    project m (fun R => crossingIndicator R A) i j =
      pendantShift m A i + pendantShift m A j + coefficient m A * cut A i j ∧
    0 ≤ pendantShift m A i ∧ 0 ≤ pendantShift m A j ∧
    (0 < coefficient m A ↔ m ≤ A.card ∨ m ≤ (opposite A).card) := by
  have ha : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hb : (opposite A).card ≤ n := by simpa using Finset.card_le_univ (opposite A)
  have shift : ∀ x, 0 ≤ pendantShift m A x := by
    intro x
    unfold pendantShift
    apply div_nonneg _ (by norm_num)
    apply sub_nonneg.mpr
    split
    · exact countSide_le ha
    · exact countSide_le hb
  refine ⟨?_, shift i, shift j, split_visibility hm A⟩
  rw [raw_count hm A hij]
  unfold pendantShift coefficient cut
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [hi, hj, opposite] <;> ring

theorem projected_decomposition {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (w : Weights n) (i j : Fin n) (hij : i ≠ j) :
    project m (diversity w) i j =
      ∑ A : Side n, w A * (pendantShift m A i + pendantShift m A j +
        coefficient m A * cut A i j) := by
  classical
  simp_rw [← (one_split_projection hm hmn _ i j hij).1, project, ite_eq_right hij,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro R _
  by_cases h : i ∈ R ∧ j ∈ R
  · simp only [h.1, h.2, and_self, ite_true, diversity, crossingIndicator]
    apply Finset.sum_congr rfl
    intro A _
    split <;> simp
  · simp [h]

theorem pendant_inverse {n : ℕ} (P K : ℝ) (hP : 0 < P) (hK : 0 ≤ K)
    (p r : Fin n → ℝ) (hr : ∀ i, r i = P * p i + K * (∑ j, p j) / 2) :
    let W := (∑ i, r i) / (P + (n : ℝ) * K / 2)
    (∑ i, p i) = W ∧ ∀ i, p i = (r i - K * W / 2) / P := by
  have hD : 0 < P + (n : ℝ) * K / 2 := by positivity
  have total : (∑ i, r i) = (∑ j, p j) * (P + (n : ℝ) * K / 2) := by
    simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [nsmul_eq_mul]
    ring
  dsimp
  have hW : (∑ i, p i) = (∑ i, r i) / (P + (n : ℝ) * K / 2) :=
    (eq_div_iff hD.ne').mpr total.symm
  refine ⟨hW, fun i => ?_⟩
  rw [← hW, hr, eq_div_iff hP.ne']
  ring

theorem invisible_crosses {n m : ℕ} (hm : 2 ≤ m) (R A : Side n)
    (hR : R.card = m) (hA : coefficient m A = 0) : crosses R A := by
  have tooLarge : ¬ (m ≤ A.card ∨ m ≤ (opposite A).card) := by
    rw [← split_visibility hm A, hA]
    exact lt_irrefl 0
  rw [crosses, ← Finset.ne_empty_iff_nonempty, ← Finset.ne_empty_iff_nonempty]
  constructor
  · intro h
    have hs : R ⊆ opposite A := by
      have hd := Finset.disjoint_iff_inter_eq_empty.mpr h
      exact fun i hi => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, Finset.disjoint_left.mp hd hi⟩
    exact tooLarge (Or.inr (hR ▸ Finset.card_le_card hs))
  · intro h
    have hs := Finset.sdiff_eq_empty_iff_subset.mp h
    exact tooLarge (Or.inl (hR ▸ Finset.card_le_card hs))

theorem visibility_threshold {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (∀ A : Side n, splitSide A → 0 < coefficient m A) ↔ 2 * m - 1 ≤ n := by
  have cardOpp (A : Side n) : (opposite A).card = n - A.card := by
    simp [opposite, Finset.card_sdiff_of_subset]
  constructor
  · intro all
    by_contra hl
    let root : Fin n := ⟨0, by omega⟩
    let ambient : Side n := Finset.univ.erase root
    have ambientCard : ambient.card = n - 1 := by simp [ambient]
    obtain ⟨A, Asub, Acount⟩ := Finset.exists_subset_card_eq (s := ambient)
      (n := m - 1) (by rw [ambientCard]; omega)
    have proper : splitSide A := by
      refine ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by rw [cardOpp, Acount]; omega), ?_⟩
      intro i hi iz
      have neq := (Finset.mem_erase.mp (Asub hi)).1
      exact neq (Fin.ext iz)
    have large := (split_visibility hm A).mp (all A proper)
    rw [cardOpp, Acount] at large
    omega
  · intro upper A _
    have cardA : A.card ≤ n := by simpa using Finset.card_le_univ A
    rw [split_visibility hm, cardOpp]
    omega

theorem boundary_kills_pendants {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (w : Weights n) {a a' b b' : Fin n}
    (hab : a ≠ b) (hab' : a ≠ b') (ha'b : a' ≠ b) (ha'b' : a' ≠ b') :
    boundary (project m (diversity w)) a a' b b' =
      ∑ A : Side n, w A * coefficient m A * boundary (cut A) a a' b b' := by
  unfold boundary
  rw [projected_decomposition hm hmn w _ _ hab, projected_decomposition hm hmn w _ _ ha'b',
      projected_decomposition hm hmn w _ _ hab', projected_decomposition hm hmn w _ _ ha'b,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  ring

private theorem sharp_finite_linear_error {α : Type} (S : Finset α) (D c : α → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) :
    let norm := (∑ R ∈ S, |c R|) * ε
    (∀ E : α → ℝ, (∀ R ∈ S, |E R - D R| ≤ ε) → |∑ R ∈ S, c R * (E R - D R)| ≤ norm) ∧
      ∃ E : α → ℝ, (∀ R ∈ S, |E R - D R| ≤ ε) ∧ |∑ R ∈ S, c R * (E R - D R)| = norm := by
  dsimp
  constructor
  · intro E bounded
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro R hR
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bounded R hR) (abs_nonneg _)
  · let E (R : α) := D R + if 0 ≤ c R then ε else -ε
    have del R : E R - D R = if 0 ≤ c R then ε else -ε := by dsimp [E]; ring
    refine ⟨E, ?_, ?_⟩
    · intro R _
      rw [del]
      split <;> simp [abs_of_nonneg hε]
    · have term R : c R * (E R - D R) = |c R| * ε := by
        rw [del]
        split
        · rw [abs_of_nonneg (by assumption)]
        · rw [abs_of_neg (lt_of_not_ge (by assumption))]
          ring
      simp_rw [term, ← Finset.sum_mul]
      exact abs_of_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hε)

theorem boundary_project_formula {n : ℕ} (m : ℕ) (D : Side n → ℝ)
    {a a' b b' : Fin n} (hab : a ≠ b) (hab' : a ≠ b')
    (ha'b : a' ≠ b) (ha'b' : a' ≠ b') :
    boundary (project m D) a a' b b' =
      ∑ R ∈ mSets n m, boundaryEntry R a a' b b' * D R := by
  unfold boundary
  simp only [project, ite_eq_right hab, ite_eq_right hab', ite_eq_right ha'b, ite_eq_right ha'b']
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro R _
  unfold boundaryEntry membershipBit
  by_cases ha : a ∈ R <;> by_cases ha' : a' ∈ R <;>
    by_cases hb : b ∈ R <;> by_cases hb' : b' ∈ R <;>
    simp [ha, ha', hb, hb'] <;> ring

theorem sharp_boundary_norm {n : ℕ} (m : ℕ) {a a' b b' : Fin n}
    (hab : a ≠ b) (hab' : a ≠ b') (ha'b : a' ≠ b) (ha'b' : a' ≠ b')
    (D : Side n → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    let error := fun E : Side n → ℝ =>
      |boundary (project m E) a a' b b' - boundary (project m D) a a' b b'|
    let bound := (∑ R ∈ mSets n m, |boundaryEntry R a a' b b'|) * ε
    (∀ E, (∀ R, R.card = m → |E R - D R| ≤ ε) → error E ≤ bound) ∧
      (∃ E, (∀ R, R.card = m → |E R - D R| ≤ ε) ∧ error E = bound) := by
  let c (R : Side n) := boundaryEntry R a a' b b'
  have error (E : Side n → ℝ) : boundary (project m E) a a' b b' -
      boundary (project m D) a a' b b' = ∑ R ∈ mSets n m, c R * (E R - D R) := by
    rw [boundary_project_formula m E hab hab' ha'b ha'b',
      boundary_project_formula m D hab hab' ha'b ha'b', ← Finset.sum_sub_distrib]
    simp [c, mul_sub]
  have mem (R : Side n) : R ∈ mSets n m ↔ R.card = m := by simp [mSets]
  obtain ⟨bound, E, hE, attains⟩ := sharp_finite_linear_error (mSets n m) D c ε hε
  dsimp
  constructor
  · intro E hE
    rw [error]
    exact bound E (fun R hR => hE R ((mem R).mp hR))
  · refine ⟨E, fun R hR => hE R ((mem R).mpr hR), ?_⟩
    rw [error]
    exact attains

end
end SubtreeNet
