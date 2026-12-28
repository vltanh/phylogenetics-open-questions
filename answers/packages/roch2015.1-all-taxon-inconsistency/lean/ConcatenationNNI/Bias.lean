module

public import ConcatenationNNI.Fitch

@[expose] public section

noncomputable section
namespace ConcatenationNNI

theorem profile_nonneg (T : Tree) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ (profile T p q).A ∧ 0 ≤ (profile T p q).B ∧ 0 ≤ (profile T p q).C := by
  induction T with
  | tip => simp [profile]
  | join L R ihL ihR =>
      rcases ihL with ⟨haL, hbL, hcL⟩
      rcases ihR with ⟨haR, hbR, hcR⟩
      dsimp only [profile]
      constructor
      · positivity
      constructor <;> positivity

theorem profile_singletons_pos (T : Tree) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (profile T p q).A ∧ 0 < (profile T p q).B := by
  induction T with
  | tip => simp [profile]
  | join L R ihL ihR =>
      rcases ihL with ⟨haL, hbL⟩
      rcases ihR with ⟨haR, hbR⟩
      have hcL := (profile_nonneg L hp.le hq.le).2.2
      have hcR := (profile_nonneg R hp.le hq.le).2.2
      dsimp only [profile]
      constructor <;> positivity

/-- Paper Lemma 3.2(a): Fitch root sets amplify the more frequent state. -/
theorem profile_order (T : Tree) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≤ q) :
    (profile T p q).B ≤ (profile T p q).A := by
  induction T with
  | tip => simp [profile]
  | join L R ihL ihR =>
      rcases profile_nonneg L hp hq with ⟨haL, hbL, hcL⟩
      rcases profile_nonneg R hp hq with ⟨haR, hbR, hcR⟩
      have hprod : (profile L p q).B * (profile R p q).B ≤
          (profile L p q).A * (profile R p q).A :=
        mul_le_mul ihL ihR hbR haL
      have hmain : p * ((profile L p q).B * (profile R p q).B) ≤
          q * ((profile L p q).A * (profile R p q).A) :=
        (mul_le_mul_of_nonneg_right hpq (mul_nonneg hbL hbR)).trans
          (mul_le_mul_of_nonneg_left hprod hq)
      have hleft := mul_le_mul_of_nonneg_right ihL hcR
      have hright := mul_le_mul_of_nonneg_left ihR hcL
      dsimp only [profile]
      nlinarith only [hmain, hleft, hright]

/-- Paper Lemma 3.2(b): every nontrivial subtree strictly amplifies a strict bias. -/
theorem profile_order_strict (T : Tree) (hT : T ≠ .tip) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p < q) :
    (profile T p q).B < (profile T p q).A := by
  cases T with
  | tip => exact False.elim (hT rfl)
  | join L R =>
      have ihL := profile_order L hp.le hq.le hpq.le
      have ihR := profile_order R hp.le hq.le hpq.le
      rcases profile_nonneg L hp.le hq.le with ⟨haL, hbL, hcL⟩
      rcases profile_nonneg R hp.le hq.le with ⟨haR, hbR, hcR⟩
      have hBL := (profile_singletons_pos L hp hq).2
      have hBR := (profile_singletons_pos R hp hq).2
      have hprod : (profile L p q).B * (profile R p q).B ≤
          (profile L p q).A * (profile R p q).A :=
        mul_le_mul ihL ihR hbR haL
      have hmain : p * ((profile L p q).B * (profile R p q).B) <
          q * ((profile L p q).A * (profile R p q).A) :=
        (mul_lt_mul_of_pos_right hpq (mul_pos hBL hBR)).trans_le
          (mul_le_mul_of_nonneg_left hprod hq.le)
      have hleft := mul_le_mul_of_nonneg_right ihL hcR
      have hright := mul_le_mul_of_nonneg_left ihR hcL
      dsimp only [profile]
      nlinarith only [hmain, hleft, hright]

theorem profile_swap (T : Tree) (p q : ℝ) :
    (profile T q p).A = (profile T p q).B ∧
    (profile T q p).B = (profile T p q).A ∧
    (profile T q p).C = (profile T p q).C := by
  induction T with
  | tip => simp [profile]
  | join L R ihL ihR =>
      rcases ihL with ⟨haL, hbL, hcL⟩
      rcases ihR with ⟨haR, hbR, hcR⟩
      simp only [profile, haL, hbL, hcL, haR, hbR, hcR]
      refine ⟨trivial, trivial, ?_⟩
      ring

theorem profile_order_reverse (T : Tree) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hqp : q ≤ p) :
    (profile T p q).A ≤ (profile T p q).B := by
  have h := profile_order T hq hp hqp
  simpa only [(profile_swap T p q).1, (profile_swap T p q).2.1] using h

theorem profile_order_reverse_strict (T : Tree) (hT : T ≠ .tip) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) :
    (profile T p q).A < (profile T p q).B := by
  have h := profile_order_strict T hT hq hp hqp
  simpa only [(profile_swap T p q).1, (profile_swap T p q).2.1] using h

theorem profile_continuous (T : Tree) :
    Continuous (fun p : ℝ => (profile T p (1-p)).A) ∧
    Continuous (fun p : ℝ => (profile T p (1-p)).B) ∧
    Continuous (fun p : ℝ => (profile T p (1-p)).C) := by
  induction T with
  | tip => exact ⟨continuous_const, continuous_const, continuous_const⟩
  | join L R ihL ihR =>
      rcases ihL with ⟨haL, hbL, hcL⟩
      rcases ihR with ⟨haR, hbR, hcR⟩
      dsimp only [profile]
      constructor
      · exact ((((continuous_const.sub continuous_id).mul haL).mul haR).add
          (haL.mul hcR)).add (hcL.mul haR)
      constructor
      · exact (((continuous_id.mul hbL).mul hbR).add (hbL.mul hcR)).add (hcL.mul hbR)
      · exact ((continuous_id.mul (continuous_const.sub continuous_id)).mul
          ((haL.mul hbR).add (hbL.mul haR))).add (hcL.mul hcR)

theorem gapDensity_continuous (C D : Tree) : Continuous (gapDensity C D) := by
  rcases profile_continuous C with ⟨haC, hbC, hcC⟩
  rcases profile_continuous D with ⟨haD, hbD, hcD⟩
  exact ((((continuous_id.mul (continuous_const.sub continuous_id)).div_const 2).mul
    (haC.sub hbC)).mul (haD.sub hbD))

theorem gapDensity_nonneg (C D : Tree) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ gapDensity C D p := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  have hf : 0 ≤ p * (1-p) / 2 :=
    div_nonneg (mul_nonneg hp.1 hq) (by norm_num)
  unfold gapDensity
  by_cases hpq : p ≤ 1-p
  · exact mul_nonneg (mul_nonneg hf (sub_nonneg.mpr (profile_order C hp.1 hq hpq)))
      (sub_nonneg.mpr (profile_order D hp.1 hq hpq))
  · have hC := sub_nonpos.mpr (profile_order_reverse C hp.1 hq (le_of_not_ge hpq))
    have hD := sub_nonpos.mpr (profile_order_reverse D hp.1 hq (le_of_not_ge hpq))
    nlinarith only [hf, mul_nonneg_of_nonpos_of_nonpos hC hD]

theorem gapDensity_pos (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hhalf : p ≠ 1/2) :
    0 < gapDensity C D p := by
  have hq : 0 < 1-p := sub_pos.mpr hp1
  have hf : 0 < p * (1-p) / 2 := by positivity
  have hpq : p ≠ 1-p := by intro h; apply hhalf; linarith
  unfold gapDensity
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact mul_pos (mul_pos hf
      (sub_pos.mpr (profile_order_strict C hC hp hq hlt)))
      (sub_pos.mpr (profile_order_strict D hD hp hq hlt))
  · have hnegC := sub_neg.mpr (profile_order_reverse_strict C hC hp hq hgt)
    have hnegD := sub_neg.mpr (profile_order_reverse_strict D hD hp hq hgt)
    have hprod := mul_pos_of_neg_of_neg hnegC hnegD
    nlinarith only [mul_pos hf hprod]

/-- Paper Theorem 3.1, sign: the strict preference holds for every biased, nondegenerate
Bernoulli leaf distribution, for arbitrary nontrivial C and D. -/
theorem bernoulli_gap_positive (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hhalf : p ≠ 1/2) :
    0 < bernoulliGap C D p := by
  have hden : 0 < 2*p*(1-p) := by positivity
  have hg := gapDensity_pos C D hC hD hp hp1 hhalf
  have hidentity : bernoulliGap C D p = (2*p*(1-p)) * gapDensity C D p := by
    rw [bernoulli_gap_factorization]
    unfold gapDensity
    ring
  rw [hidentity]
  exact mul_pos hden hg

theorem bernoulli_gap_half (C D : Tree) : bernoulliGap C D (1/2) = 0 := by
  have hC := (profile_swap C (1/2) (1/2)).1
  have hD := (profile_swap D (1/2) (1/2)).1
  rw [bernoulli_gap_factorization]
  norm_num only [show (1 : ℝ) - 1/2 = 1/2 by norm_num]
  rw [hC]
  ring

theorem gapDensity_quotient (C D : Tree) (p : ℝ) :
    gapDensity C D p = bernoulliGap C D p / (2*p*(1-p)) := by
  rw [bernoulli_gap_factorization]
  unfold gapDensity
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : 1-p = 0
  · simp [hq]
  field_simp [hp, hq]
  <;> ring

/-- Paper Theorem 4.1(a): the polynomial density equals the expected-score beta integral. -/
theorem firstOrderGap_as_expectation (C D : Tree) :
    firstOrderGap C D = ∫ p in (0 : ℝ)..1, bernoulliGap C D p / (2*p*(1-p)) := by
  unfold firstOrderGap
  apply intervalIntegral.integral_congr
  intro p hp
  exact gapDensity_quotient C D p

/-- Paper Theorem 4.1(b): a strictly positive first-order gap for every pair of nontrivial
rooted binary subtrees, regardless of their sizes or shapes. -/
theorem firstOrderGap_pos (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip) :
    0 < firstOrderGap C D := by
  unfold firstOrderGap
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    (gapDensity_continuous C D).continuousOn
  · intro p hp
    exact gapDensity_nonneg C D ⟨hp.1.le, hp.2⟩
  · refine ⟨1/4, ?_, ?_⟩
    · constructor <;> norm_num
    · exact gapDensity_pos C D hC hD (by norm_num) (by norm_num) (by norm_num)

/-- Paper Theorem 4.1(c): this local family has a positive gap exactly when neither attached
subtree is a singleton. -/
theorem firstOrderGap_pos_iff (C D : Tree) :
    0 < firstOrderGap C D ↔ C ≠ .tip ∧ D ≠ .tip := by
  constructor
  · intro h
    constructor
    · intro hC
      subst C
      simpa [firstOrderGap, gapDensity, profile] using h
    · intro hD
      subst D
      simpa [firstOrderGap, gapDensity, profile] using h
  · rintro ⟨hC, hD⟩
    exact firstOrderGap_pos C D hC hD

theorem leaves_comb (k : ℕ) : leaves (comb k) = k+1 := by
  induction k with
  | zero => simp [comb, leaves]
  | succ k ih => simp [comb, leaves, ih]; omega

theorem comb_ne_tip {k : ℕ} (hk : 0 < k) : comb k ≠ .tip := by
  cases k with
  | zero => omega
  | succ k => simp [comb]

/-- Paper Corollary 4.2: an explicit witness at every n≥6. -/
theorem all_taxon_certificate {n : ℕ} (hn : 6 ≤ n) :
    ∃ C D : Tree, leaves (worse C D) = n ∧ leaves (better C D) = n ∧
      0 < firstOrderGap C D := by
  refine ⟨.join .tip .tip, comb (n-5), ?_, ?_, ?_⟩
  · simp only [worse, AC_BD, leaves, leaves_comb]
    omega
  · simp only [better, AB_CD, leaves, leaves_comb]
    omega
  · exact firstOrderGap_pos _ _ (by simp) (comb_ne_tip (by omega))

end ConcatenationNNI
