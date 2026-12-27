import ClusterCoincidence.Defs

noncomputable section
open scoped BigOperators

namespace ClusterCoincidence
variable {α : Type*} [DecidableEq α]

theorem child_mem {F : Finset (Finset α)} {C D : Finset α}
    (h : D ∈ children F C) : D ∈ F := (Finset.mem_filter.mp h).1

theorem child_ssubset {F : Finset (Finset α)} {C D : Finset α}
    (h : D ∈ children F C) : D ⊂ C := (Finset.mem_filter.mp h).2.1

theorem clean_subset (F : Finset (Finset α)) (C : Finset α) : clean F C ⊆ C :=
  Finset.sdiff_subset

theorem arity_pos {F : Finset (Finset α)} {C : Finset α} (hC : C.Nonempty) :
    0 < arity F C := by
  by_cases h : children F C = ∅
  · simpa [arity, clean, h] using Finset.card_pos.mpr hC
  · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    unfold arity
    omega

theorem arity_ne_zero {F : Finset (Finset α)} {C : Finset α} (hC : C.Nonempty) :
    (arity F C : ℝ) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt (arity_pos hC)

theorem esCoeff_rec (F : Finset (Finset α)) (C : Finset α) (x : α) :
    esCoeff F C x = (indicator (clean F C) x +
      ∑ D ∈ (children F C).attach, esCoeff F D.1 x) / arity F C := by
  rw [esCoeff]

/-- Lemma 2.1: a recurrence certificate determines the constructed coefficients uniquely. -/
theorem esCoeff_unique (F : Finset (Finset α)) (q : Finset α → α → ℝ)
    (hq : ∀ C ∈ F, ∀ x, q C x = (indicator (clean F C) x +
      ∑ D ∈ (children F C).attach, q D.1 x) / arity F C) :
    ∀ C ∈ F, ∀ x, esCoeff F C x = q C x := by
  have aux : ∀ n : ℕ, ∀ C : Finset α, C.card = n → C ∈ F →
      ∀ x, esCoeff F C x = q C x := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    intro C hc hC x
    rw [esCoeff_rec, hq C hC x]
    congr 2
    apply Finset.sum_congr rfl
    intro D hD
    apply ih D.1.card
    · rw [← hc]
      exact Finset.card_lt_card (child_ssubset D.property)
    · rfl
    · exact child_mem D.property
  intro C hC x
  exact aux C.card C rfl hC x

/-- Lemma 2.1: the equal-splits recursion never allocates to a taxon outside a cluster. -/
theorem esCoeff_support (F : Finset (Finset α)) (C : Finset α) (x : α)
    (hx : x ∉ C) : esCoeff F C x = 0 := by
  have aux : ∀ n : ℕ, ∀ D : Finset α, D.card = n → x ∉ D → esCoeff F D x = 0 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    intro D hd hxD
    rw [esCoeff_rec]
    have hclean : indicator (clean F D) x = 0 := by
      have h : x ∉ clean F D := fun hx => hxD (clean_subset F D hx)
      simp [indicator, h]
    have hsum : (∑ E ∈ (children F D).attach, esCoeff F E.1 x) = 0 := by
      apply Finset.sum_eq_zero
      intro E hE
      apply ih E.1.card
      · rw [← hd]
        exact Finset.card_lt_card (child_ssubset E.property)
      · rfl
      · intro hxE
        exact hxD ((Finset.ssubset_iff_subset_ne.mp (child_ssubset E.property)).1 hxE)
    rw [hclean, hsum]
    simp
  exact aux C.card C rfl hx

/-- Lemma 2.1: equivalence with the source's three-case definition, including clean taxa. -/
theorem esCoeff_source_cases (F : Finset (Finset α)) (C : Finset α) (x : α) :
    esCoeff F C x = if x ∉ C then 0 else
      if x ∈ clean F C then (1 : ℝ) / arity F C else
        (∑ D ∈ (children F C).attach, esCoeff F D.1 x) / arity F C := by
  by_cases hx : x ∈ C
  · simp only [hx, not_true_eq_false, if_false]
    by_cases hc : x ∈ clean F C
    · rw [if_pos hc, esCoeff_rec]
      have hsum : (∑ D ∈ (children F C).attach, esCoeff F D.1 x) = 0 := by
        apply Finset.sum_eq_zero
        intro D hD
        apply esCoeff_support
        intro hxD
        exact (Finset.mem_sdiff.mp hc).2
          (Finset.mem_biUnion.mpr ⟨D.1, D.property, hxD⟩)
      simp [indicator, hc, hsum]
    · rw [if_neg hc, esCoeff_rec]
      simp [indicator, hc]
  · rw [if_pos hx, esCoeff_support F C x hx]

/-- Theorem 2.2, forward construction: uniform local coverage propagates through all levels. -/
theorem coefficients_of_balanced {F : Finset (Finset α)} (hF : Valid F)
    (hb : Balanced F) : CoefficientsEqual F := by
  have aux : ∀ n : ℕ, ∀ C : Finset α, C.card = n → C ∈ F →
      ∀ x, esCoeff F C x = uniformCoeff C x := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    intro C hc hC x
    have hsum : (∑ D ∈ (children F C).attach, esCoeff F D.1 x) =
        ∑ D ∈ children F C, uniformCoeff D x := by
      calc
        _ = ∑ D ∈ (children F C).attach, uniformCoeff D.1 x := by
          apply Finset.sum_congr rfl
          intro D hD
          apply ih D.1.card
          · rw [← hc]
            exact Finset.card_lt_card (child_ssubset D.property)
          · rfl
          · exact child_mem D.property
        _ = _ := Finset.sum_attach (children F C) (fun D => uniformCoeff D x)
    rw [esCoeff_rec, hsum, hb C hC x]
    exact mul_div_cancel_left₀ (uniformCoeff C x) (arity_ne_zero (hF C hC))
  intro C hC x
  exact aux C.card C rfl hC x

/-- Theorem 2.2, necessity: equality on each cluster forces its incidence condition. -/
theorem balanced_of_coefficients {F : Finset (Finset α)} (hF : Valid F)
    (he : CoefficientsEqual F) : Balanced F := by
  intro C hC x
  have hsum : (∑ D ∈ (children F C).attach, esCoeff F D.1 x) =
      ∑ D ∈ children F C, uniformCoeff D x := by
    calc
      _ = ∑ D ∈ (children F C).attach, uniformCoeff D.1 x := by
        apply Finset.sum_congr rfl
        intro D hD
        exact he D.1 (child_mem D.property) x
      _ = _ := Finset.sum_attach (children F C) (fun D => uniformCoeff D x)
  have hh := he C hC x
  rw [esCoeff_rec, hsum] at hh
  simpa [mul_comm] using (div_eq_iff (arity_ne_zero (hF C hC))).mp hh

theorem coefficients_iff_balanced {F : Finset (Finset α)} (hF : Valid F) :
    CoefficientsEqual F ↔ Balanced F :=
  by exact ⟨balanced_of_coefficients hF, coefficients_of_balanced hF⟩

theorem score_bump (F : Finset (Finset α)) (r : Finset α → α → ℝ)
    {C : Finset α} (hC : C ∈ F) (x : α) :
    score F r (bump C) x = score F r (fun _ => 1) x + r C x := by
  simp [score, bump, add_mul, Finset.sum_add_distrib, ite_mul, hC]

theorem bump_positive (F : Finset (Finset α)) (C : Finset α) :
    PositiveWeights F (bump C) := by
  intro D hD
  simp only [bump]
  split_ifs <;> norm_num

/-- Theorem 2.3: two strictly positive probes isolate each coefficient. -/
theorem positive_scores_iff_balanced {F : Finset (Finset α)} (hF : Valid F) :
    (∀ w, PositiveWeights F w → ∀ x, ES F w x = FP F w x) ↔ Balanced F := by
  constructor
  · intro h
    apply balanced_of_coefficients hF
    intro C hC x
    have h0 := h (fun _ => 1) (by intro D hD; norm_num) x
    have h1 := h (bump C) (bump_positive F C) x
    change score F (esCoeff F) (bump C) x = score F uniformCoeff (bump C) x at h1
    rw [score_bump F _ hC, score_bump F _ hC] at h1
    change score F (esCoeff F) (fun _ => 1) x =
      score F uniformCoeff (fun _ => 1) x at h0
    linarith
  · intro hb w hw x
    unfold ES FP score
    apply Finset.sum_congr rfl
    intro C hC
    rw [coefficients_of_balanced hF hb C hC x]

/-- Corollary 2.4: the witness weights can be chosen from an explicit finite family. -/
theorem unit_or_bump_witness {F : Finset (Finset α)} (hF : Valid F)
    (hb : ¬ Balanced F) :
    (∃ x, ES F (fun _ => 1) x ≠ FP F (fun _ => 1) x) ∨
    (∃ C ∈ F, ∃ x, ES F (bump C) x ≠ FP F (bump C) x) := by
  by_contra h
  push_neg at h
  apply hb
  apply balanced_of_coefficients hF
  intro C hC x
  have h0 := h.1 x
  have h1 := h.2 C hC x
  change score F (esCoeff F) (bump C) x = score F uniformCoeff (bump C) x at h1
  rw [score_bump F _ hC, score_bump F _ hC] at h1
  change score F (esCoeff F) (fun _ => 1) x = score F uniformCoeff (fun _ => 1) x at h0
  linarith

/-- Corollary 2.4: failure is witnessed by unit weights or one unit-weight bump. -/
theorem positive_score_witness {F : Finset (Finset α)} (hF : Valid F)
    (hb : ¬ Balanced F) :
    ∃ w, PositiveWeights F w ∧ ∃ x, ES F w x ≠ FP F w x := by
  by_contra h
  push_neg at h
  apply hb
  apply (positive_scores_iff_balanced hF).mp
  intro w hw x
  exact h w hw x

section FiniteTaxa
variable [Fintype α]

theorem sum_indicator (C : Finset α) : (∑ x : α, indicator C x) = C.card := by
  simp [indicator]

theorem uniform_complete {C : Finset α} (hC : C.Nonempty) :
    (∑ x : α, uniformCoeff C x) = 1 := by
  simp only [uniformCoeff]
  rw [← Finset.sum_div, sum_indicator]
  apply div_self
  exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr hC)

/-- Lemma 2.1: completeness, proved for the literal recursive coefficients. -/
theorem es_complete {F : Finset (Finset α)} (hF : Valid F) {C : Finset α}
    (hC : C ∈ F) : (∑ x : α, esCoeff F C x) = 1 := by
  have aux : ∀ n : ℕ, ∀ D : Finset α, D.card = n → D ∈ F →
      (∑ x : α, esCoeff F D x) = 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    intro D hd hD
    calc
      (∑ x : α, esCoeff F D x) =
          ∑ x : α, (indicator (clean F D) x +
            ∑ E ∈ (children F D).attach, esCoeff F E.1 x) / arity F D := by
        apply Finset.sum_congr rfl
        intro x hx
        exact esCoeff_rec F D x
      _ = ((∑ x : α, indicator (clean F D) x) +
            ∑ E ∈ (children F D).attach, ∑ x : α, esCoeff F E.1 x) /
            arity F D := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_comm]
      _ = ((clean F D).card + (children F D).card : ℝ) / arity F D := by
        rw [sum_indicator]
        congr 2
        calc
          (∑ E ∈ (children F D).attach, ∑ x : α, esCoeff F E.1 x) =
              ∑ _E ∈ (children F D).attach, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro E hE
            apply ih E.1.card
            · rw [← hd]
              exact Finset.card_lt_card (child_ssubset E.property)
            · rfl
            · exact child_mem E.property
          _ = _ := by simp
      _ = 1 := by
        have hn := arity_ne_zero (F := F) (hF D hD)
        convert div_self hn using 1 <;> simp [arity, Nat.cast_add, add_comm]
  exact aux C.card C rfl hC

theorem total_score (F : Finset (Finset α)) (r : Finset α → α → ℝ)
    (hr : ∀ C ∈ F, (∑ x : α, r C x) = 1) (w : Finset α → ℝ) :
    (∑ x : α, score F r w x) = ∑ C ∈ F, w C := by
  unfold score
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C hC
  rw [← Finset.mul_sum, hr C hC, mul_one]

theorem discrepancy_sum_zero {F : Finset (Finset α)} (hF : Valid F)
    (w : Finset α → ℝ) : (∑ x : α, (ES F w x - FP F w x)) = 0 := by
  rw [Finset.sum_sub_distrib]
  change (∑ x : α, score F (esCoeff F) w x) -
    (∑ x : α, score F uniformCoeff w x) = 0
  rw [total_score F _ (fun C hC => es_complete hF hC),
    total_score F _ (fun C hC => uniform_complete (hF C hC))]
  exact sub_self _

theorem children_singleton {F : Finset (Finset α)} (hF : Valid F) (y : α) :
    children F {y} = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro D hD
  have hlt := Finset.card_lt_card (child_ssubset hD)
  have hpos := Finset.card_pos.mpr (hF D (child_mem hD))
  simp only [Finset.card_singleton] at hlt
  omega

theorem uniform_singleton (y x : α) :
    uniformCoeff {y} x = if x = y then 1 else 0 := by
  simp [uniformCoeff, indicator]

theorem es_singleton {F : Finset (Finset α)} (hF : Valid F) (y x : α) :
    esCoeff F {y} x = if x = y then 1 else 0 := by
  rw [esCoeff_rec]
  have hz : (∑ D ∈ (children F {y}).attach, esCoeff F D.1 x) = 0 := by
    apply Finset.sum_eq_zero
    intro D _
    have hn : (children F {y}).Nonempty := ⟨D.1, D.2⟩
    exact (hn.ne_empty (children_singleton hF y)).elim
  rw [hz]
  simp [children_singleton hF, clean, arity, indicator]

/-- Lemma 3.1: adding singleton weights calibrates both indices in exactly the same way. -/
theorem score_singletonAdjust {F : Finset (Finset α)}
    (hs : ∀ x : α, {x} ∈ F) (r : Finset α → α → ℝ)
    (hr : ∀ y x, r {y} x = if x = y then 1 else 0)
    (w : Finset α → ℝ) (a : α → ℝ) (x : α) :
    score F r (singletonAdjust w a) x = score F r w x + a x := by
  unfold score singletonAdjust
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  simp [ite_mul, hs, hr, mul_ite]

theorem calibration_positive (p d : α → ℝ) (x : α) : 0 < calibration p d x := by
  have hterm : |p x + d x / 2| ≤ ∑ y : α, |p y + d y / 2| :=
    Finset.single_le_sum (fun y _ => abs_nonneg (p y + d y / 2)) (Finset.mem_univ x)
  have habs := le_abs_self (p x + d x / 2)
  unfold calibration
  linarith

theorem singletonAdjust_positive {F : Finset (Finset α)} {w : Finset α → ℝ}
    (hw : PositiveWeights F w) {a : α → ℝ} (ha : ∀ x, 0 ≤ a x) :
    PositiveWeights F (singletonAdjust w a) := by
  intro C hC
  apply add_pos_of_pos_of_nonneg (hw C hC)
  apply Finset.sum_nonneg
  intro x hx
  split_ifs <;> simp_all

theorem exists_gap_of_zero_sum [Nonempty α] (d : α → ℝ)
    (hz : (∑ x : α, d x) = 0) (hne : ∃ x, d x ≠ 0) :
    ∃ x y, d y < d x := by
  by_contra h
  push_neg at h
  obtain ⟨x, hx⟩ := hne
  have heq : ∀ y, d y = d x := fun y => le_antisymm (h y x) (h x y)
  have hc : (Fintype.card α : ℝ) * d x = 0 := by
    simpa only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hz
  have hn : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact hx ((mul_eq_zero.mp hc).resolve_left hn)

/-- Theorem 3.2: an explicit positive singleton calibration turns a score gap into a reversal. -/
theorem calibrated_reversal {F : Finset (Finset α)} (hF : Valid F)
    (hs : ∀ x : α, {x} ∈ F) (w : Finset α → ℝ) (hw : PositiveWeights F w)
    (x y : α) (hg : ES F w y - FP F w y < ES F w x - FP F w x) :
    let v := singletonAdjust w (calibration (FP F w) (fun z => ES F w z - FP F w z))
    PositiveWeights F v ∧ FP F v x < FP F v y ∧ ES F v y < ES F v x := by
  let d := fun z => ES F w z - FP F w z
  let a := calibration (FP F w) d
  change PositiveWeights F (singletonAdjust w a) ∧
    FP F (singletonAdjust w a) x < FP F (singletonAdjust w a) y ∧
    ES F (singletonAdjust w a) y < ES F (singletonAdjust w a) x
  refine ⟨singletonAdjust_positive hw (fun z => le_of_lt (calibration_positive _ _ z)), ?_, ?_⟩
  · change score F uniformCoeff (singletonAdjust w a) x <
      score F uniformCoeff (singletonAdjust w a) y
    rw [score_singletonAdjust hs _ uniform_singleton, score_singletonAdjust hs _ uniform_singleton]
    change FP F w x + a x < FP F w y + a y
    dsimp [a, calibration, d]
    linarith
  · change score F (esCoeff F) (singletonAdjust w a) y <
      score F (esCoeff F) (singletonAdjust w a) x
    rw [score_singletonAdjust hs _ (es_singleton hF),
      score_singletonAdjust hs _ (es_singleton hF)]
    change ES F w y + a y < ES F w x + a x
    dsimp [a, calibration, d]
    linarith

/-- Corollary 3.3: every unbalanced system containing the singletons has a positive reversal. -/
theorem positive_ranking_reversal [Nonempty α] {F : Finset (Finset α)}
    (hF : Valid F) (hs : ∀ x : α, {x} ∈ F) (hb : ¬ Balanced F) :
    ∃ w, PositiveWeights F w ∧ ∃ x y, FP F w x < FP F w y ∧ ES F w y < ES F w x := by
  obtain ⟨w, hw, hne⟩ := positive_score_witness hF hb
  have hne' : ∃ z, ES F w z - FP F w z ≠ 0 := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, sub_ne_zero.mpr hz⟩
  obtain ⟨x, y, hg⟩ := exists_gap_of_zero_sum
    (fun z => ES F w z - FP F w z) (discrepancy_sum_zero hF w) hne'
  have h := calibrated_reversal hF hs w hw x y hg
  exact ⟨_, h.1, x, y, h.2⟩

theorem universal_rankings_iff_balanced [Nonempty α] {F : Finset (Finset α)}
    (hF : Valid F) (hs : ∀ x : α, {x} ∈ F) :
    (∀ w, PositiveWeights F w → SameRanking (FP F w) (ES F w)) ↔ Balanced F := by
  constructor
  · intro hr
    by_contra hb
    obtain ⟨w, hw, x, y, hfp, hes⟩ := positive_ranking_reversal hF hs hb
    exact (not_le_of_gt hes) ((hr w hw x y).mp (le_of_lt hfp))
  · intro hb w hw x y
    have he := (positive_scores_iff_balanced hF).mpr hb w hw
    rw [he x, he y]

end FiniteTaxa
end ClusterCoincidence
