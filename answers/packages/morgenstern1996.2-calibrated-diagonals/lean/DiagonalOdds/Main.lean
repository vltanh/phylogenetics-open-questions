import DiagonalOdds.Defs

open DiagonalOdds
open scoped BigOperators

namespace DiagonalOddsChallenge

private theorem normalized_counts {A : Type*} [Fintype A] (p c : A → ℝ)
    (hp : ∀ a, 0 < p a) (hsum : ∑ a, p a = 1) (hc : ∀ a, 0 ≤ c a)
    {η : ℝ} (hη : 0 < η) :
    (∀ a, 0 < (c a + η * p a) / ((∑ b, c b) + η)) ∧
      (∑ a, (c a + η * p a) / ((∑ b, c b) + η)) = 1 := by
  have hD : 0 < (∑ b, c b) + η :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun a _ => hc a) hη
  refine ⟨fun a => div_pos (add_pos_of_nonneg_of_pos (hc a) (mul_pos hη (hp a))) hD, ?_⟩
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one,
    div_self hD.ne']

theorem smoothed_model_is_valid {A : Type*} [Fintype A] (Q₀ : Model A) (valid₀ : Q₀.Valid)
    (C₀ : A → ℝ) (C : A → A → ℝ) (nonneg₀ : ∀ a, 0 ≤ C₀ a)
    (nonneg : ∀ a b, 0 ≤ C a b) (η : ℝ) (positive : 0 < η) :
    (fittedModel Q₀ C₀ C η).Valid := by
  obtain ⟨hInit, hInitSum, hTrans, hTransSum⟩ := valid₀
  have hInitial := normalized_counts Q₀.initial C₀ hInit hInitSum nonneg₀ positive
  have hRow a := normalized_counts (Q₀.transition a) (C a)
    (hTrans a) (hTransSum a) (nonneg a) positive
  exact ⟨hInitial.1, hInitial.2, fun a => (hRow a).1, fun a => (hRow a).2⟩

private theorem tailProbability_pos {A : Type*} [Fintype A] (Q : Model A) (hQ : Q.Valid)
    (a : A) (w : List A) : 0 < tailProbability Q a w := by
  induction w generalizing a with
  | nil => simp [tailProbability]
  | cons b w ih =>
    exact mul_pos (hQ.2.2.1 a b) (ih b)

private theorem wordProbability_pos {A : Type*} [Fintype A] (Q : Model A) (hQ : Q.Valid)
    (w : List A) : 0 < wordProbability Q w := by
  cases w with
  | nil => simp [wordProbability]
  | cons a w => exact mul_pos (hQ.1 a) (tailProbability_pos Q hQ a w)

private theorem normalized_tail_score {A : Type*} [Fintype A] (Q₀ Q₁ : Model A)
    (h₀ : Q₀.Valid) (h₁ : Q₁.Valid) (a : A) (word : List A) :
    Real.log (tailProbability Q₁ a word / tailProbability Q₀ a word) =
      tailScore Q₀ Q₁ a word := by
  induction word generalizing a with
  | nil => simp [tailProbability, tailScore]
  | cons b rest ih =>
    rw [tailProbability, tailProbability, mul_div_mul_comm,
      Real.log_mul (div_pos (h₁.2.2.1 a b) (h₀.2.2.1 a b)).ne'
        (div_pos (tailProbability_pos Q₁ h₁ b rest) (tailProbability_pos Q₀ h₀ b rest)).ne',
      ih b]
    rfl

theorem normalized_segment_score {A : Type*} [Fintype A] (Q₀ Q₁ : Model A)
    (valid₀ : Q₀.Valid) (valid₁ : Q₁.Valid) (a : A) (word : List A) :
    Real.log (odds Q₀ Q₁ (a :: word)) = boundaryScore Q₀ Q₁ a + tailScore Q₀ Q₁ a word := by
  rw [odds, wordProbability, wordProbability, mul_div_mul_comm,
    Real.log_mul (div_pos (valid₁.1 a) (valid₀.1 a)).ne'
      (div_pos (tailProbability_pos Q₁ valid₁ a word) (tailProbability_pos Q₀ valid₀ a word)).ne',
    normalized_tail_score Q₀ Q₁ valid₀ valid₁]
  rfl

private theorem tailProbability_snoc {A : Type*} (Q : Model A) (a b c : A)
    (word : List A) :
    tailProbability Q a (word ++ [b, c]) =
      tailProbability Q a (word ++ [b]) * Q.transition b c := by
  induction word generalizing a with
  | nil => simp [tailProbability]
  | cons d rest ih =>
    rw [List.cons_append, List.cons_append, tailProbability, tailProbability, ih d, mul_assoc]

private theorem wordProbability_snoc {A : Type*} (Q : Model A) (a b : A)
    (word : List A) :
    wordProbability Q (word ++ [a, b]) =
      wordProbability Q (word ++ [a]) * Q.transition a b := by
  cases word with
  | nil => simp [wordProbability, tailProbability]
  | cons c rest =>
    rw [List.cons_append, List.cons_append, wordProbability, wordProbability, tailProbability_snoc,
      mul_assoc]

theorem prefix_ratio_martingale {A : Type*} [Fintype A] (Q₀ Q₁ : Model A)
    (valid₀ : Q₀.Valid) (valid₁ : Q₁.Valid) (a : A) (word : List A) :
    (∑ b, Q₀.transition a b * odds Q₀ Q₁ (word ++ [a, b])) =
      odds Q₀ Q₁ (word ++ [a]) := by
  calc
    _ = ∑ b, odds Q₀ Q₁ (word ++ [a]) * Q₁.transition a b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [odds, wordProbability_snoc, wordProbability_snoc, mul_div_mul_comm, odds]
      field_simp [(valid₀.2.2.1 a b).ne']
    _ = _ := by rw [← Finset.mul_sum, valid₁.2.2.2 a, mul_one]

private theorem entropy_term {v q : ℝ} (hv : 0 < v) (hq : 0 < q) :
    let gap := q - v + v * Real.log (v / q)
    0 ≤ gap ∧ (gap = 0 ↔ v = q) := by
  dsimp
  have hLog : Real.log (v / q) = -Real.log (q / v) := by
    rw [Real.log_div hv.ne' hq.ne', Real.log_div hq.ne' hv.ne']
    ring
  rw [hLog]
  by_cases h : v = q
  · subst q
    simp [div_self hv.ne']
  · have hRatio : q / v ≠ 1 := by
      intro he
      exact h ((div_eq_iff hv.ne').mp he ▸ by ring)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hq hv) hRatio
    have hMult := mul_lt_mul_of_pos_left hlt hv
    have hScale : v * (q / v - 1) = q - v := by field_simp
    rw [hScale] at hMult
    refine ⟨by linarith, ?_⟩
    exact iff_of_false (by linarith) h

private theorem relative_entropy_law {A : Type*} [Fintype A] (v q : A → ℝ)
    (posV : ∀ a, 0 < v a) (posQ : ∀ a, 0 < q a)
    (sumV : ∑ a, v a = 1) (sumQ : ∑ a, q a = 1) :
    0 ≤ relativeEntropy v q ∧
      (relativeEntropy v q = 0 ↔ ∀ a, v a = q a) := by
  let term := fun a => q a - v a + v a * Real.log (v a / q a)
  have hSum : (∑ a, term a) = relativeEntropy v q := by
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, sumQ, sumV, sub_self,
      zero_add, relativeEntropy]
  rw [← hSum]
  refine ⟨Finset.sum_nonneg (fun a _ => (entropy_term (posV a) (posQ a)).1), ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => (entropy_term (posV a) (posQ a)).1)]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun a => (entropy_term (posV a) (posQ a)).2

theorem adjacent_information_zero {A : Type*} [Fintype A] (Q₁ : Model A) (valid₁ : Q₁.Valid) :
    0 ≤ adjacentInformation Q₁ ∧
    (adjacentInformation Q₁ = 0 ↔ ∀ a b, Q₁.transition a b = Q₁.initial b) := by
  have row a := relative_entropy_law (Q₁.transition a) Q₁.initial
    (valid₁.2.2.1 a) valid₁.1 (valid₁.2.2.2 a) valid₁.2.1
  have hNonneg a : 0 ≤ Q₁.initial a * relativeEntropy (Q₁.transition a) Q₁.initial :=
    mul_nonneg (valid₁.1 a).le (row a).1
  refine ⟨Finset.sum_nonneg fun a _ => hNonneg a, ?_⟩
  unfold adjacentInformation
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hNonneg a)]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, (valid₁.1 _).ne', false_or]
  exact forall_congr' fun a => (row a).2

theorem best_normalized_column_score {A : Type*} [Fintype A]
    (v q s : A → ℝ) (posV : ∀ a, 0 < v a) (posQ : ∀ a, 0 < q a)
    (sumV : ∑ a, v a = 1) (sumQ : ∑ a, q a = 1)
    (norm : ∑ a, q a * Real.exp (s a) ≤ 1) :
    (∑ a, v a * s a) ≤ relativeEntropy v q ∧
      (∑ a, q a * Real.exp (Real.log (v a / q a))) = 1 ∧
      (∑ a, v a * Real.log (v a / q a)) = relativeEntropy v q := by
  let Z := ∑ a, q a * Real.exp (s a)
  have hZ : 0 < Z := by
    obtain ⟨a, _ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [sumQ]; exact one_ne_zero)
    exact Finset.sum_pos' (fun b _ => mul_nonneg (posQ b).le (Real.exp_pos _).le)
      ⟨a, Finset.mem_univ a, mul_pos (posQ a) (Real.exp_pos _)⟩
  let r := fun a => q a * Real.exp (s a) / Z
  have hR a : 0 < r a := div_pos (mul_pos (posQ a) (Real.exp_pos _)) hZ
  have hRSum : ∑ a, r a = 1 := by
    simp only [r, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hEntropy := (relative_entropy_law v r posV hR sumV hRSum).1
  have hLog a : Real.log (v a / r a) = Real.log (v a / q a) - s a + Real.log Z := by
    rw [Real.log_div (posV a).ne' (hR a).ne', Real.log_div (posV a).ne' (posQ a).ne']
    unfold r
    rw [Real.log_div (mul_pos (posQ a) (Real.exp_pos _)).ne' hZ.ne',
      Real.log_mul (posQ a).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hIdentity : relativeEntropy v r =
      relativeEntropy v q - (∑ a, v a * s a) + Real.log Z := by
    unfold relativeEntropy
    simp_rw [hLog, mul_add, mul_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sumV, one_mul]
  rw [hIdentity] at hEntropy
  have hLogZ : Real.log Z ≤ 0 := Real.log_nonpos hZ.le norm
  refine ⟨by linarith, ?_, rfl⟩
  calc
    _ = ∑ a, v a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Real.exp_log (div_pos (posV a) (posQ a))]
      field_simp [(posQ a).ne']
    _ = 1 := sumV

theorem equal_counts_different_odds :
    let a : BinaryPair := (0, 0)
    let b : BinaryPair := (0, 1)
    odds uniformBinaryRows parityAlternative [a, a, b, b] = 9 / 8 ∧
    odds uniformBinaryRows parityAlternative [a, b, a, b] = 1 / 8 := by
  norm_num [odds, uniformBinaryRows, iid, parityAlternative, wordProbability, tailProbability]

private theorem sum_words_cons {A : Type*} [Fintype A] {n : ℕ}
    (f : (Fin (n + 1) → A) → ℝ) :
    (∑ w, f w) = ∑ a, ∑ w : Fin n → A, f (Fin.cons a w) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => A)
  calc
    _ = ∑ w : A × (Fin n → A), f (e w) :=
      Fintype.sum_equiv e.symm _ _ (fun w => by simp)
    _ = _ := Fintype.sum_prod_type _

private theorem tail_mass {A : Type*} [Fintype A] (Q : Model A) (hQ : Q.Valid)
    (a : A) (n : ℕ) : (∑ w : Fin n → A, tailProbability Q a (List.ofFn w)) = 1 := by
  induction n generalizing a with
  | zero => simp [List.ofFn_zero, tailProbability]
  | succ n ih =>
    rw [sum_words_cons]
    simp only [List.ofFn_cons, tailProbability, ← Finset.mul_sum, ih, mul_one, hQ.2.2.2]

private noncomputable def tailCrossingMass {A : Type*} [Fintype A]
    (Q₀ Q₁ : Model A) (u : ℝ) (a : A) (mass₀ mass₁ : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ w : Fin n → A, if ∃ k ≤ n,
      u * (mass₀ * tailProbability Q₀ a ((List.ofFn w).take k)) ≤
        mass₁ * tailProbability Q₁ a ((List.ofFn w).take k)
    then mass₀ * tailProbability Q₀ a (List.ofFn w) else 0

private theorem tail_crossing_bound {A : Type*} [Fintype A]
    (Q₀ Q₁ : Model A) (h₀ : Q₀.Valid) (h₁ : Q₁.Valid)
    (u : ℝ) (a : A) (mass₀ mass₁ : ℝ) (hM : 0 ≤ mass₁) (n : ℕ) :
    u * tailCrossingMass Q₀ Q₁ u a mass₀ mass₁ n ≤ mass₁ := by
  classical
  induction n generalizing a mass₀ mass₁ with
  | zero =>
    simp only [tailCrossingMass, Nat.le_zero, exists_eq_left, List.take_zero,
      List.ofFn_zero, tailProbability, mul_one, Fintype.sum_unique]
    split
    · assumption
    · simpa using hM
  | succ n ih =>
    by_cases hNow : u * mass₀ ≤ mass₁
    · unfold tailCrossingMass
      have all_cross (w : Fin (n + 1) → A) :
          ∃ k ≤ n + 1, u * (mass₀ * tailProbability Q₀ a ((List.ofFn w).take k)) ≤
            mass₁ * tailProbability Q₁ a ((List.ofFn w).take k) :=
        ⟨0, Nat.zero_le _, by simpa [tailProbability] using hNow⟩
      simp only [all_cross, ite_true, ← Finset.mul_sum, tail_mass Q₀ h₀, mul_one]
      exact hNow
    · have split_tail : tailCrossingMass Q₀ Q₁ u a mass₀ mass₁ (n + 1) =
          ∑ b, tailCrossingMass Q₀ Q₁ u b (mass₀ * Q₀.transition a b)
            (mass₁ * Q₁.transition a b) n := by
        unfold tailCrossingMass
        rw [sum_words_cons]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro w _
        rw [List.ofFn_cons, tailProbability, ← mul_assoc]
        congr 1
        apply propext
        constructor
        · rintro ⟨k, hk, hHit⟩
          cases k with
          | zero => exact (hNow (by simpa [tailProbability] using hHit)).elim
          | succ k => exact ⟨k, by omega, by simpa [tailProbability, mul_assoc] using hHit⟩
        · rintro ⟨k, hk, hHit⟩
          exact ⟨k + 1, by omega, by simpa [tailProbability, mul_assoc] using hHit⟩
      rw [split_tail, Finset.mul_sum]
      calc
        _ ≤ ∑ b, mass₁ * Q₁.transition a b :=
          Finset.sum_le_sum fun b _ => ih b _ _ (mul_nonneg hM (h₁.2.2.1 a b).le)
        _ = _ := by rw [← Finset.mul_sum, h₁.2.2.2 a, mul_one]

/-- Finite maximum over all nonempty prefixes at a fixed start. -/
theorem finite_prefix_bound {A : Type*} [Fintype A] (Q₀ Q₁ : Model A)
    (valid₀ : Q₀.Valid) (valid₁ : Q₁.Valid) (H : ℕ) (u : ℝ) (positive : 0 < u) :
    prefixMass Q₀ Q₁ H u ≤ 1 / u := by
  classical
  cases H with
  | zero =>
    simp only [prefixMass, Nat.le_zero, Fintype.sum_unique]
    split
    · rename_i h
      obtain ⟨l, hl, hu, _⟩ := h
      omega
    · positivity
  | succ H =>
    have hSplit : prefixMass Q₀ Q₁ (H + 1) u =
        ∑ a, tailCrossingMass Q₀ Q₁ u a (Q₀.initial a) (Q₁.initial a) H := by
      unfold prefixMass tailCrossingMass
      rw [sum_words_cons]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro w _
      rw [List.ofFn_cons, wordProbability]
      congr 1
      apply propext
      constructor
      · rintro ⟨k, hk, hkH, hHit⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hDen := wordProbability_pos Q₀ valid₀ ((a :: List.ofFn w).take (k + 1))
        exact ⟨k, by omega, by
          simpa only [List.take_succ_cons, wordProbability] using
            (le_div_iff₀ hDen).mp hHit⟩
      · rintro ⟨k, hk, hHit⟩
        have hDen := wordProbability_pos Q₀ valid₀ ((a :: List.ofFn w).take (k + 1))
        refine ⟨k + 1, by omega, by omega, (le_div_iff₀ hDen).mpr ?_⟩
        simpa only [List.take_succ_cons, wordProbability] using hHit
    apply (le_div_iff₀ positive).mpr
    rw [hSplit, mul_comm, Finset.mul_sum, ← valid₁.2.1]
    exact Finset.sum_le_sum fun a _ =>
      tail_crossing_bound Q₀ Q₁ valid₀ valid₁ u a _ _ (valid₁.1 a).le H

private theorem tail_score_difference {A : Type*} [Fintype A] (Q₀ Q₁ : Model A)
    (h₀ : Q₀.Valid) (h₁ : Q₁.Valid) (a : A) (w : List A) :
    tailScore Q₀ Q₁ a w - tailScore Q₀ (iid Q₁.initial) a w =
      tailScore (iid Q₁.initial) Q₁ a w := by
  induction w generalizing a with
  | nil => simp [tailScore]
  | cons b w ih =>
    have hStep : stepScore Q₀ Q₁ a b - stepScore Q₀ (iid Q₁.initial) a b =
        stepScore (iid Q₁.initial) Q₁ a b := by
      simp only [stepScore, iid, Real.log_div (h₁.2.2.1 a b).ne' (h₀.2.2.1 a b).ne',
        Real.log_div (h₁.1 b).ne' (h₀.2.2.1 a b).ne',
        Real.log_div (h₁.2.2.1 a b).ne' (h₁.1 b).ne']
      ring
    simp only [tailScore]
    linarith [ih b]

private theorem iid_valid {A : Type*} [Fintype A] (Q : Model A) (hQ : Q.Valid) :
    (iid Q.initial).Valid :=
  ⟨hQ.1, hQ.2.1, fun _ => hQ.1, fun _ => hQ.2.1⟩

private noncomputable def conditionalGain {A : Type*} [Fintype A] (Q : Model A)
    (a : A) (n : ℕ) : ℝ :=
  ∑ w : Fin n → A, tailProbability Q a (List.ofFn w) *
    tailScore (iid Q.initial) Q a (List.ofFn w)

private theorem conditional_gain_succ {A : Type*} [Fintype A] (Q : Model A)
    (hQ : Q.Valid) (a : A) (n : ℕ) :
    conditionalGain Q a (n + 1) =
      relativeEntropy (Q.transition a) Q.initial +
        ∑ b, Q.transition a b * conditionalGain Q b n := by
  unfold conditionalGain relativeEntropy
  rw [sum_words_cons, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [List.ofFn_cons, tailProbability, tailScore]
  calc
    _ = ∑ w : Fin n → A,
        ((Q.transition a b * stepScore (iid Q.initial) Q a b) * tailProbability Q b (List.ofFn w) +
          Q.transition a b * (tailProbability Q b (List.ofFn w) *
            tailScore (iid Q.initial) Q b (List.ofFn w))) := by
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, tail_mass Q hQ, mul_one]
      rfl

private theorem stationary_tail_gain {A : Type*} [Fintype A] (Q : Model A)
    (hQ : Q.Valid) (hS : Q.Stationary) (n : ℕ) :
    (∑ a, Q.initial a * conditionalGain Q a n) = (n : ℝ) * adjacentInformation Q := by
  induction n with
  | zero => simp [conditionalGain, List.ofFn_zero, tailScore]
  | succ n ih =>
    calc
      _ = adjacentInformation Q +
          ∑ a, ∑ b, (Q.initial a * Q.transition a b) * conditionalGain Q b n := by
        simp_rw [conditional_gain_succ Q hQ, mul_add, Finset.mul_sum, mul_assoc,
          Finset.sum_add_distrib, adjacentInformation]
      _ = adjacentInformation Q + ∑ b, Q.initial b * conditionalGain Q b n := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [← Finset.sum_mul, hS b]
      _ = _ := by rw [ih, Nat.cast_succ]; ring

theorem expected_adjacent_gain {A : Type*} [Fintype A] (Q₀ Q₁ : Model A)
    (valid₀ : Q₀.Valid) (valid₁ : Q₁.Valid) (stationary : Q₁.Stationary) (l : ℕ) :
    logMean Q₁ Q₀ Q₁ l - logMean Q₁ Q₀ (iid Q₁.initial) l =
      ((l - 1 : ℕ) : ℝ) * adjacentInformation Q₁ := by
  cases l with
  | zero => simp [logMean, List.ofFn_zero, odds, wordProbability]
  | succ l =>
    rw [show l + 1 - 1 = l by omega, ← stationary_tail_gain Q₁ valid₁ stationary]
    unfold logMean
    rw [← Finset.sum_sub_distrib, sum_words_cons]
    apply Finset.sum_congr rfl
    intro a _
    unfold conditionalGain
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [List.ofFn_cons, wordProbability]
    rw [← mul_sub, normalized_segment_score Q₀ Q₁ valid₀ valid₁,
      normalized_segment_score Q₀ (iid Q₁.initial) valid₀ (iid_valid Q₁ valid₁)]
    have hBoundary : boundaryScore Q₀ Q₁ a = boundaryScore Q₀ (iid Q₁.initial) a := rfl
    rw [← hBoundary, add_sub_add_left_eq_sub, tail_score_difference Q₀ Q₁ valid₀ valid₁]
    rw [mul_assoc]

private theorem word_mass {A : Type*} [Fintype A] (Q : Model A) (hQ : Q.Valid)
    (n : ℕ) : (∑ w : Fin n → A, wordProbability Q (List.ofFn w)) = 1 := by
  cases n with
  | zero => simp [List.ofFn_zero, wordProbability]
  | succ n =>
    rw [sum_words_cons]
    simp only [List.ofFn_cons, wordProbability, ← Finset.mul_sum, tail_mass Q hQ,
      mul_one, hQ.2.1]

private theorem word_mean_drop_one {A : Type*} [Fintype A] (Q : Model A)
    (hQ : Q.Valid) (hS : Q.Stationary) (n : ℕ) (f : List A → ℝ) :
    (∑ w : Fin (n + 1) → A, wordProbability Q (List.ofFn w) * f ((List.ofFn w).drop 1)) =
      ∑ w : Fin n → A, wordProbability Q (List.ofFn w) * f (List.ofFn w) := by
  cases n with
  | zero =>
    have hDrop (w : Fin 1 → A) : (List.ofFn w).drop 1 = [] := by
      exact List.drop_eq_nil_iff.mpr (by simp)
    rw [show (∑ w : Fin 1 → A, wordProbability Q (List.ofFn w) * f ((List.ofFn w).drop 1)) =
        (∑ w : Fin 1 → A, wordProbability Q (List.ofFn w)) * f [] by
          simp only [hDrop, ← Finset.sum_mul]]
    rw [word_mass Q hQ]
    simp [List.ofFn_zero, wordProbability]
  | succ n =>
    rw [sum_words_cons, sum_words_cons]
    simp only [List.ofFn_cons, List.drop_succ_cons, List.drop_zero, wordProbability]
    simp_rw [sum_words_cons (n := n), List.ofFn_cons, tailProbability, mul_assoc,
      ← Finset.mul_sum]
    let g (b : A) := ∑ w : Fin n → A, tailProbability Q b (List.ofFn w) * f (b :: List.ofFn w)
    change (∑ a, Q.initial a * ∑ b, Q.transition a b * g b) = ∑ b, Q.initial b * g b
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul, hS b]

private theorem word_mean_drop {A : Type*} [Fintype A] (Q : Model A)
    (hQ : Q.Valid) (hS : Q.Stationary) (k n : ℕ) (f : List A → ℝ) :
    (∑ w : Fin (n + k) → A, wordProbability Q (List.ofFn w) * f ((List.ofFn w).drop k)) =
      ∑ w : Fin n → A, wordProbability Q (List.ofFn w) * f (List.ofFn w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (∑ w : Fin ((n + k) + 1) → A,
      wordProbability Q (List.ofFn w) * f ((List.ofFn w).drop (k + 1))) = _
    simp_rw [show ∀ w : List A, w.drop (k + 1) = (w.drop 1).drop k by
      intro w
      rw [List.drop_drop, Nat.add_comm]]
    rw [word_mean_drop_one Q hQ hS (n + k) (fun w => f (w.drop k)), ih]

private theorem sum_words_snoc {A : Type*} [Fintype A] {n : ℕ}
    (f : (Fin (n + 1) → A) → ℝ) :
    (∑ w, f w) = ∑ w : Fin n → A, ∑ a, f (Fin.snoc w a) := by
  let e := Fin.snocEquiv (fun _ : Fin (n + 1) => A)
  calc
    _ = ∑ w : A × (Fin n → A), f (e w) :=
      Fintype.sum_equiv e.symm _ _ (fun w => by simp)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rfl

private theorem word_sum_snoc {A : Type*} [Fintype A] (Q : Model A) (hQ : Q.Valid)
    (w : List A) : (∑ a, wordProbability Q (w ++ [a])) = wordProbability Q w := by
  induction w using List.reverseRecOn with
  | nil => simp [wordProbability, tailProbability, hQ.2.1]
  | append_singleton w b ih =>
    have hAppend (a : A) : (w ++ [b]) ++ [a] = w ++ [b, a] := by simp
    simp_rw [hAppend, wordProbability_snoc Q b, ← Finset.mul_sum]
    rw [hQ.2.2.2 b, mul_one]

private theorem word_mean_take {A : Type*} [Fintype A] (Q : Model A)
    (hQ : Q.Valid) (k n : ℕ) (f : List A → ℝ) :
    (∑ w : Fin (n + k) → A, wordProbability Q (List.ofFn w) * f ((List.ofFn w).take n)) =
      ∑ w : Fin n → A, wordProbability Q (List.ofFn w) * f (List.ofFn w) := by
  induction k with
  | zero =>
    change (∑ w : Fin n → A, wordProbability Q (List.ofFn w) * f ((List.ofFn w).take n)) = _
    apply Finset.sum_congr rfl
    intro w _
    rw [List.take_of_length_le (by simp)]
  | succ k ih =>
    change (∑ w : Fin ((n + k) + 1) → A,
      wordProbability Q (List.ofFn w) * f ((List.ofFn w).take n)) = _
    rw [sum_words_snoc, ← ih]
    apply Finset.sum_congr rfl
    intro w _
    have hLen : n ≤ (List.ofFn w).length := by simp
    have hWord (a : A) : List.ofFn (Fin.snoc w a) = List.ofFn w ++ [a] := by
      rw [List.ofFn_succ', Fin.snoc_last, List.concat_eq_append]
      congr
      funext i
      simp
    simp_rw [hWord, List.take_append_of_le_length hLen, ← Finset.sum_mul, word_sum_snoc Q hQ]

private theorem word_mean_slice {A : Type*} [Fintype A] (Q : Model A)
    (hQ : Q.Valid) (hS : Q.Stationary) (m i h : ℕ) (hi : i + h ≤ m) (f : List A → ℝ) :
    (∑ w : Fin m → A, wordProbability Q (List.ofFn w) * f (((List.ofFn w).drop i).take h)) =
      ∑ w : Fin h → A, wordProbability Q (List.ofFn w) * f (List.ofFn w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = (h + k) + i := ⟨m - i - h, by omega⟩
  calc
    _ = ∑ w : Fin (h + k) → A, wordProbability Q (List.ofFn w) * f ((List.ofFn w).take h) :=
      word_mean_drop Q hQ hS i (h + k) (fun w => f (w.take h))
    _ = _ := word_mean_take Q hQ k h f

private theorem independent_valid {A B : Type*} [Fintype A] [Fintype B]
    (X : Model A) (Y : Model B) (hX : X.Valid) (hY : Y.Valid) :
    (independent X Y).Valid := by
  refine ⟨fun a => mul_pos (hX.1 a.1) (hY.1 a.2), ?_,
    fun a b => mul_pos (hX.2.2.1 a.1 b.1) (hY.2.2.1 a.2 b.2), ?_⟩
  · simp [independent, Fintype.sum_prod_type, ← Finset.mul_sum, hX.2.1, hY.2.1]
  · intro a
    simp [independent, Fintype.sum_prod_type, ← Finset.mul_sum, hX.2.2.2, hY.2.2.2]

private theorem length_zip_probabilities {A B : Type*} (X : Model A) (Y : Model B)
    {x : List A} {y : List B} (h : x.length = y.length) :
    wordProbability (independent X Y) (x.zip y) =
      wordProbability X x * wordProbability Y y := by
  have hTail (a : A) (b : B) (x : List A) (y : List B) (h : x.length = y.length) :
      tailProbability (independent X Y) (a, b) (x.zip y) =
        tailProbability X a x * tailProbability Y b y := by
    induction x generalizing a b y with
    | nil =>
      have : y = [] := List.length_eq_zero_iff.mp h.symm
      simp [this, tailProbability]
    | cons c x ih =>
      cases y with
      | nil => simp at h
      | cons d y =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        simp only [List.zip_cons_cons, tailProbability]
        rw [ih c d y h]
        unfold independent
        ring
  cases x with
  | nil =>
    have : y = [] := List.length_eq_zero_iff.mp h.symm
    simp [this, wordProbability]
  | cons a x =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zip_cons_cons, wordProbability]
      rw [hTail a b x y h]
      unfold independent
      ring

private theorem zip_ofFn {A B : Type*} {n : ℕ} (x : Fin n → A) (y : Fin n → B) :
    (List.ofFn x).zip (List.ofFn y) = List.ofFn (fun i => (x i, y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.zip_cons_cons]
    rw [ih]

private theorem scan_mean_slices {A B : Type*} [Fintype A] [Fintype B]
    (X : Model A) (Y : Model B) (hX : X.Valid) (hY : Y.Valid)
    (sX : X.Stationary) (sY : Y.Stationary) (m n i j h : ℕ)
    (hi : i + h ≤ m) (hj : j + h ≤ n) (f : List A → List B → ℝ) :
    (∑ x : Fin m → A, ∑ y : Fin n → B,
      wordProbability X (List.ofFn x) * wordProbability Y (List.ofFn y) *
      f (((List.ofFn x).drop i).take h) (((List.ofFn y).drop j).take h)) =
      ∑ x : Fin h → A, ∑ y : Fin h → B,
        wordProbability X (List.ofFn x) * wordProbability Y (List.ofFn y) *
        f (List.ofFn x) (List.ofFn y) := by
  calc
    _ = ∑ x : Fin m → A, ∑ y : Fin h → B,
        wordProbability X (List.ofFn x) * wordProbability Y (List.ofFn y) *
          f (((List.ofFn x).drop i).take h) (List.ofFn y) := by
      apply Finset.sum_congr rfl
      intro x _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [word_mean_slice Y hY sY n j h hj (f (((List.ofFn x).drop i).take h))]
    _ = _ := by
      rw [Finset.sum_comm]
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      simp_rw [mul_right_comm (wordProbability X _) (wordProbability Y _) (f _ _),
        mul_comm (_ * _) (wordProbability Y _), ← Finset.mul_sum]
      rw [word_mean_slice X hX sX m i h hi (fun w => f w (List.ofFn y))]

private noncomputable def hitIndicator {A : Type*} (Q₀ Q₁ : Model A) (h : ℕ) (u : ℝ)
    (word : List A) : ℝ := by
  classical
  exact if ∃ l : ℕ, 1 ≤ l ∧ l ≤ h ∧ u ≤ odds Q₀ Q₁ (word.take l) then 1 else 0

private theorem hit_nonnegative {A : Type*} (Q₀ Q₁ : Model A) (h : ℕ) (u : ℝ)
    (word : List A) : 0 ≤ hitIndicator Q₀ Q₁ h u word := by
  unfold hitIndicator
  split <;> norm_num

private theorem paired_prefix_mass {A B : Type*} [Fintype A] [Fintype B]
    (X : Model A) (Y : Model B) (Q₁ : Model (A × B)) (h : ℕ) (u : ℝ) :
    (∑ x : Fin h → A, ∑ y : Fin h → B,
      wordProbability X (List.ofFn x) * wordProbability Y (List.ofFn y) *
        hitIndicator (independent X Y) Q₁ h u ((List.ofFn x).zip (List.ofFn y))) =
      prefixMass (independent X Y) Q₁ h u := by
  classical
  let e := Equiv.arrowProdEquivProdArrow (Fin h) (fun _ => A) (fun _ => B)
  let weight (p : (Fin h → A) × (Fin h → B)) :=
    wordProbability X (List.ofFn p.1) * wordProbability Y (List.ofFn p.2) *
      hitIndicator (independent X Y) Q₁ h u ((List.ofFn p.1).zip (List.ofFn p.2))
  change (∑ x, ∑ y, weight (x, y)) = _
  rw [← Fintype.sum_prod_type weight]
  apply Fintype.sum_equiv e.symm
  intro w
  have hLen : (List.ofFn w.1).length = (List.ofFn w.2).length := by simp
  unfold weight
  rw [← length_zip_probabilities X Y hLen, zip_ofFn]
  change _ = if ∃ l, 1 ≤ l ∧ l ≤ h ∧
      u ≤ odds (independent X Y) Q₁ ((List.ofFn (fun i => (w.1 i, w.2 i))).take l)
    then wordProbability (independent X Y) (List.ofFn (fun i => (w.1 i, w.2 i))) else 0
  unfold hitIndicator
  split <;> simp_all

private theorem zip_slice_take {A B : Type*} {x : List A} {y : List B}
    {h l : ℕ} (hle : l ≤ h) :
    ((x.take h).zip (y.take h)).take l = (x.zip y).take l := by
  simp only [List.zip_eq_zipWith, List.take_zipWith, List.take_take, min_eq_left hle]

/-- A union bound over all start pairs, with arbitrary dependence between their scan events. -/
theorem all_starts_all_lengths {A B : Type*} [Fintype A] [Fintype B]
    (X : Model A) (Y : Model B) (Q₁ : Model (A × B))
    (validX : X.Valid) (validY : Y.Valid) (valid₁ : Q₁.Valid)
    (stationaryX : X.Stationary) (stationaryY : Y.Stationary) (m n : ℕ)
    (positiveM : 0 < m) (positiveN : 0 < n) (α : ℝ) (level : α ∈ Set.Ioo (0 : ℝ) 1) :
    scanMass X Y Q₁ m n ((m : ℝ) * n / α) ≤ α := by
  classical
  let u := (m : ℝ) * n / α
  have hM : (0 : ℝ) < m := by exact_mod_cast positiveM
  have hN : (0 : ℝ) < n := by exact_mod_cast positiveN
  have hu : 0 < u := div_pos (mul_pos hM hN) level.1
  let horizon (p : Fin m × Fin n) := min (m - p.1.val) (n - p.2.val)
  let contribution (p : Fin m × Fin n) (x : Fin m → A) (y : Fin n → B) :=
    wordProbability X (List.ofFn x) * wordProbability Y (List.ofFn y) *
      hitIndicator (independent X Y) Q₁ (horizon p) u
        ((((List.ofFn x).drop p.1.val).take (horizon p)).zip
          (((List.ofFn y).drop p.2.val).take (horizon p)))
  have nonnegative p x y : 0 ≤ contribution p x y :=
    mul_nonneg (mul_nonneg (wordProbability_pos X validX _).le
      (wordProbability_pos Y validY _).le) (hit_nonnegative _ _ _ _ _)
  have mass_by_start (p : Fin m × Fin n) :
      (∑ x, ∑ y, contribution p x y) =
        prefixMass (independent X Y) Q₁ (horizon p) u := by
    have hi : p.1.val + horizon p ≤ m := by
      have hp := p.1.isLt
      have hh : horizon p ≤ m - p.1.val := min_le_left _ _
      omega
    have hj : p.2.val + horizon p ≤ n := by
      have hp := p.2.isLt
      have hh : horizon p ≤ n - p.2.val := min_le_right _ _
      omega
    unfold contribution
    rw [scan_mean_slices X Y validX validY stationaryX stationaryY
      m n p.1.val p.2.val (horizon p) hi hj
      (fun x y => hitIndicator (independent X Y) Q₁ (horizon p) u (x.zip y))]
    exact paired_prefix_mass X Y Q₁ (horizon p) u
  change scanMass X Y Q₁ m n u ≤ α
  calc
    _ ≤ ∑ x, ∑ y, ∑ p, contribution p x y := by
      unfold scanMass
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      split
      · rename_i h
        obtain ⟨D, ⟨hl, hi, hj⟩, hHit⟩ := h
        let p : Fin m × Fin n := (⟨D.i, by omega⟩, ⟨D.j, by omega⟩)
        have hh : D.length ≤ horizon p := by
          change D.length ≤ min (m - D.i) (n - D.j)
          exact le_min (by omega) (by omega)
        have chosen : contribution p x y =
            wordProbability X (List.ofFn x) * wordProbability Y (List.ofFn y) := by
          unfold contribution hitIndicator
          rw [ite_eq_left, mul_one]
          exact ⟨D.length, by omega, hh, by simpa only [zip_slice_take hh, p, diagonal] using hHit⟩
        rw [← chosen]
        exact Finset.single_le_sum (fun q _ => nonnegative q x y) (Finset.mem_univ p)
      · exact Finset.sum_nonneg fun p _ => nonnegative p x y
    _ = ∑ p, prefixMass (independent X Y) Q₁ (horizon p) u := by
      simp_rw [← mass_by_start]
      rw [show (∑ x, ∑ y, ∑ p, contribution p x y) =
          ∑ x, ∑ p, ∑ y, contribution p x y by
            apply Finset.sum_congr rfl
            intro x _
            exact Finset.sum_comm,
        Finset.sum_comm]
    _ ≤ ∑ _ : Fin m × Fin n, 1 / u :=
      Finset.sum_le_sum fun p _ =>
        finite_prefix_bound (independent X Y) Q₁ (independent_valid X Y validX validY)
          valid₁ (horizon p) u hu
    _ = α := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, u]
      field_simp [hM.ne', hN.ne', level.1.ne']

end DiagonalOddsChallenge
