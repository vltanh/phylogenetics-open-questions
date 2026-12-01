import QRInconsistency.FiniteDefs
import QRInconsistency.Scores

/-! Elementary, finite-data proof of a positive QR failure probability.
This source is a reviewed proof draft, not a compiled Lean certificate. -/
namespace QRInconsistency

open scoped BigOperators

theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  unfold indicator
  split_ifs <;> norm_num

theorem indicator_le_one (P : Prop) : indicator P ≤ 1 := by
  classical
  unfold indicator
  split_ifs <;> norm_num

theorem indicator_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  classical
  unfold indicator
  split_ifs <;> simp_all

theorem expectation_mono (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (n : ℕ) {f g : History n → ℝ} (h : ∀ w, f w ≤ g w) :
    expectation p n f ≤ expectation p n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (ih fun w => h (i, w)) (hp i)

theorem expectation_add (p : QuintetVector) (n : ℕ) (f g : History n → ℝ) :
    expectation p n (fun w => f w + g w) = expectation p n f + expectation p n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expectation, ih, mul_add, Finset.sum_add_distrib]

theorem expectation_smul (p : QuintetVector) (n : ℕ) (c : ℝ) (f : History n → ℝ) :
    expectation p n (fun w => c * f w) = c * expectation p n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expectation, ih]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem expectation_const (p : QuintetVector) (hpsum : ∑ i, p i = 1)
    (n : ℕ) (c : ℝ) : expectation p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expectation, ih, ← Finset.sum_mul, hpsum, one_mul]

theorem expectation_sum {α : Type*} [Fintype α] (p : QuintetVector)
    (n : ℕ) (f : α → History n → ℝ) :
    expectation p n (fun w => ∑ a, f a w) = ∑ a, expectation p n (f a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expectation, ih, Finset.mul_sum]
    exact Finset.sum_comm

theorem expectation_nonneg (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (n : ℕ) {f : History n → ℝ} (hf : ∀ w, 0 ≤ f w) :
    0 ≤ expectation p n f := by
  induction n with
  | zero => exact hf ()
  | succ n ih =>
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (ih fun w => hf (i, w))

theorem expectation_rename (p : QuintetVector) (e : Equiv.Perm (Fin 15))
    (he : ∀ i, p (e i) = p i) (n : ℕ) (f : History n → ℝ) :
    expectation p n (fun w => f (rename e n w)) = expectation p n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expectation, rename]
    calc
      (∑ i, p i * expectation p n (fun w => f (e i, rename e n w))) =
          ∑ i, p (e i) * expectation p n (fun w => f (e i, w)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ih (fun w => f (e i, w)), he]
      _ = ∑ i, p i * expectation p n (fun w => f (i, w)) :=
        Equiv.sum_comp e (fun i => p i * expectation p n (fun w => f (i, w)))

theorem count_rename (e : Equiv.Perm (Fin 15)) (n : ℕ)
    (w : History n) (i : Fin 15) :
    count n (rename e n w) i = count n w (e.symm i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count, rename, ih]
    simp only [e.apply_eq_iff_eq_symm_apply]

theorem empirical_rename (e : Equiv.Perm (Fin 15)) (n : ℕ)
    (w : History n) (i : Fin 15) :
    empirical n (rename e n w) i = empirical n w (e.symm i) := by
  simp only [empirical, count_rename]

theorem middlePermutation_involutive (k : Fin 6) (i : Fin 15) :
    middlePermutation k (middlePermutation k i) = i := by
  fin_cases k <;> fin_cases i <;> decide

theorem middlePermutation_preserves (p : QuintetVector) {q : ℝ}
    (hm : MiddleMass p q) (k : Fin 6) (i : Fin 15) :
    p (middlePermutation k i) = p i := by
  rcases hm with ⟨ha, hb, hc, hd⟩
  fin_cases k <;> fin_cases i <;>
    simp [middlePermutation, Equiv.swap_apply_def, ha, hb, hc, hd]

theorem middlePermutation_symm (k : Fin 6) (i : Fin 15) :
    (middlePermutation k).symm i = middlePermutation k i := by
  apply (middlePermutation k).injective
  rw [Equiv.apply_symm_apply, middlePermutation_involutive]

/-- The two opposite orientations of one cut cannot both have a small contrast
unless its squared imbalance is bounded by its two within-pair differences. -/
theorem opposite_cut_bound (x s a b : ℝ)
    (hp : 2 * |x + s| ≤ |a| + |b|)
    (hm : 2 * |x - s| ≤ |a| + |b|) :
    2 * s ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have hp2 : (2 * |x + s|) ^ 2 ≤ (|a| + |b|) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hp
  have hm2 : (2 * |x - s|) ^ 2 ≤ (|a| + |b|) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hm
  nlinarith [sq_abs (x + s), sq_abs (x - s), sq_abs a, sq_abs b,
    sq_nonneg (|a| - |b|), sq_nonneg x]

/-- Six assignments cover every nonconstant four-vector, independently of the
two upper-class counts.  This is the finite substitute for a Gaussian argument. -/
theorem six_cones_cover (f : QuintetVector) (hne : f 4 ≠ f 11) :
    ∃ k : Fin 6, ConeEvent (fun i => f (middlePermutation k i)) := by
  by_contra h
  push_neg at h
  have h0 := h (0 : Fin 6)
  have h1 := h (1 : Fin 6)
  have h2 := h (2 : Fin 6)
  have h3 := h (3 : Fin 6)
  have h4 := h (4 : Fin 6)
  have h5 := h (5 : Fin 6)
  simp only [ConeEvent, cone, within, contrast, middlePermutation,
    Equiv.refl_apply, Equiv.trans_apply, Equiv.swap_apply_def] at h0 h1 h2 h3 h4 h5
  norm_num [Equiv.swap_apply_def] at h0 h1 h2 h3 h4 h5
  rw [add_comm (|f 5 - f 8|) (|f 4 - f 11|)] at h3
  rw [abs_sub_comm (f 8) (f 11), abs_sub_comm (f 5) (f 4),
    add_comm (|f 11 - f 8|) (|f 4 - f 5|)] at h4
  rw [abs_sub_comm (f 5) (f 11)] at h2 h5
  rw [add_comm (|f 11 - f 5|) (|f 4 - f 8|)] at h5
  have hcut1 : 2 * (f 4 + f 11 - f 5 - f 8) ^ 2 ≤
      (f 4 - f 11) ^ 2 + (f 5 - f 8) ^ 2 := by
    apply opposite_cut_bound (f 1 - f 2)
    · convert h0 using 1 <;> congr 2 <;> ring
    · convert h3 using 1 <;> congr 2 <;> ring
  have hcut2 : 2 * (f 4 + f 5 - f 11 - f 8) ^ 2 ≤
      (f 4 - f 5) ^ 2 + (f 11 - f 8) ^ 2 := by
    apply opposite_cut_bound (f 1 - f 2)
    · convert h1 using 1 <;> congr 2 <;> ring
    · convert h4 using 1 <;> congr 2 <;> ring
  have hcut3 : 2 * (f 4 + f 8 - f 11 - f 5) ^ 2 ≤
      (f 4 - f 8) ^ 2 + (f 11 - f 5) ^ 2 := by
    apply opposite_cut_bound (f 1 - f 2)
    · convert h2 using 1 <;> congr 2 <;> ring
    · convert h5 using 1 <;> congr 2 <;> ring
  have hs : (f 4 - f 11) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (f 4 - f 5), sq_nonneg (f 4 - f 8),
      sq_nonneg (f 11 - f 5), sq_nonneg (f 11 - f 8), sq_nonneg (f 5 - f 8)]
  exact hne (by nlinarith [sq_nonneg (f 4 - f 11)])

theorem cone_probability_lower (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    {q : ℝ} (hm : MiddleMass p q) (n : ℕ) :
    probability p n (fun w => empirical n w 4 ≠ empirical n w 11) ≤
      6 * probability p n (fun w => ConeEvent (empirical n w)) := by
  classical
  have pointwise (w : History n) :
      indicator (empirical n w 4 ≠ empirical n w 11) ≤
        ∑ k : Fin 6, indicator (ConeEvent (empirical n (rename (middlePermutation k) n w))) := by
    by_cases hne : empirical n w 4 ≠ empirical n w 11
    · obtain ⟨k, hk⟩ := six_cones_cover (empirical n w) hne
      have hrew : ConeEvent (empirical n (rename (middlePermutation k) n w)) := by
        have he : empirical n (rename (middlePermutation k) n w) =
            fun i => empirical n w (middlePermutation k i) := by
          funext i
          rw [empirical_rename, middlePermutation_symm]
        rw [he]
        exact hk
      have hs := Finset.single_le_sum
        (fun (j : Fin 6) _ => indicator_nonneg
          (ConeEvent (empirical n (rename (middlePermutation j) n w)))) (Finset.mem_univ k)
      simpa [indicator, hne, hrew] using hs
    · simpa [indicator, hne] using
        (Finset.sum_nonneg fun (k : Fin 6) _ =>
          indicator_nonneg (ConeEvent (empirical n (rename (middlePermutation k) n w))))
  have he := expectation_mono p hp n pointwise
  rw [expectation_sum] at he
  have hi (k : Fin 6) :
      expectation p n (fun w => indicator
        (ConeEvent (empirical n (rename (middlePermutation k) n w)))) =
        probability p n (fun w => ConeEvent (empirical n w)) :=
    expectation_rename p (middlePermutation k) (middlePermutation_preserves p hm k) n
      (fun w => indicator (ConeEvent (empirical n w)))
  simp only [hi] at he
  simpa [probability] using he

theorem mass_except_atom (p : QuintetVector) (hpsum : ∑ i, p i = 1)
    (a : Fin 15) : (∑ i, p i * indicator (i ≠ a)) = 1 - p a := by
  classical
  have hsplit : (∑ i, p i) = p a + ∑ i, p i * indicator (i ≠ a) := by
    calc
      (∑ i, p i) = ∑ i, ((if i = a then p i else 0) +
          p i * indicator (i ≠ a)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = a <;> simp [indicator, h]
      _ = p a + ∑ i, p i * indicator (i ≠ a) := by
        rw [Finset.sum_add_distrib]
        simp
  linarith

/-- Whatever the previous counts, one final draw leaves them unequal with
probability at least 2q.  No asymptotic anticoncentration result is used. -/
theorem final_draw_gap (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {q : ℝ} (ha : p 4 = q) (hb : p 11 = q)
    (hq : q ≤ 1 / 3) (a b : ℝ) :
    2 * q ≤ ∑ i : Fin 15, p i * indicator
      (a + (if i = 4 then 1 else 0) ≠ b + (if i = 11 then 1 else 0)) := by
  classical
  rcases lt_trichotomy a b with hab | hab | hab
  · have hsum : (∑ i : Fin 15, p i * indicator (i ≠ 4)) ≤
        ∑ i : Fin 15, p i * indicator
          (a + (if i = 4 then 1 else 0) ≠ b + (if i = 11 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hp i)
      apply indicator_mono
      intro hi
      simp only [if_neg hi]
      split_ifs <;> linarith
    rw [mass_except_atom p hpsum, ha] at hsum
    linarith
  · subst b
    have he (i : Fin 15) :
        indicator (a + (if i = 4 then 1 else 0) ≠ a + (if i = 11 then 1 else 0)) =
          indicator (i = 4) + indicator (i = 11) := by
      by_cases h4 : i = 4 <;> by_cases h11 : i = 11 <;>
        simp_all [indicator]
    simp only [he, mul_add, Finset.sum_add_distrib]
    simpa [indicator, ha, hb, two_mul] using (le_refl (2 * q))
  · have hsum : (∑ i : Fin 15, p i * indicator (i ≠ 11)) ≤
        ∑ i : Fin 15, p i * indicator
          (a + (if i = 4 then 1 else 0) ≠ b + (if i = 11 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hp i)
      apply indicator_mono
      intro hi
      simp only [if_neg hi]
      split_ifs <;> linarith
    rw [mass_except_atom p hpsum, hb] at hsum
    linarith

theorem empirical_gap_probability (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {q : ℝ} (ha : p 4 = q) (hb : p 11 = q)
    (hq : q ≤ 1 / 3) (n : ℕ) :
    2 * q ≤ probability p (n + 1)
      (fun w => empirical (n + 1) w 4 ≠ empirical (n + 1) w 11) := by
  classical
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hcond (w : History n) := final_draw_gap p hp hpsum ha hb hq
    (count n w 4) (count n w 11)
  have he := expectation_mono p hp n hcond
  rw [expectation_const p hpsum, expectation_sum] at he
  simp only [expectation_smul] at he
  simpa [probability, expectation, empirical, count, div_left_inj' hn,
    add_comm, Nat.cast_add, Nat.cast_one] using he

theorem finite_cone_mass (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {q : ℝ} (hm : MiddleMass p q)
    (hq : q ≤ 1 / 3) (n : ℕ) :
    q / 3 ≤ probability p (n + 1) (fun w => ConeEvent (empirical (n + 1) w)) := by
  have hgap := empirical_gap_probability p hp hpsum hm.1 hm.2.1 hq n
  have hcone := cone_probability_lower p hp hm (n + 1)
  linarith

/-- A deterministic score comparison transfers the full finite categorical
cone bound, losing only the probability of leaving its order neighborhood. -/
theorem finite_failure_mass (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {q weight : ℝ} (hm : MiddleMass p q)
    (hq : q ≤ 1 / 3) (n : ℕ)
    (hscore : ∀ f, ValidOrder f → ConeEvent f → StrictWrong weight f) :
    q / 3 - probability p (n + 1) (fun w => ¬ValidOrder (empirical (n + 1) w)) ≤
      probability p (n + 1) (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  classical
  have hpoint (w : History (n + 1)) :
      indicator (ConeEvent (empirical (n + 1) w)) ≤
        indicator (StrictWrong weight (empirical (n + 1) w)) +
        indicator (¬ValidOrder (empirical (n + 1) w)) := by
    by_cases hvalid : ValidOrder (empirical (n + 1) w)
    · have h := indicator_mono (hscore _ hvalid)
      simpa [indicator, hvalid] using h
    · have h := indicator_le_one (ConeEvent (empirical (n + 1) w))
      have hz := indicator_nonneg (StrictWrong weight (empirical (n + 1) w))
      rw [show indicator (¬ValidOrder (empirical (n + 1) w)) = 1 by
        simp [indicator, hvalid]]
      linarith
  have he := expectation_mono p hp (n + 1) hpoint
  rw [expectation_add] at he
  have hc := finite_cone_mass p hp hpsum hm hq n
  change probability p (n + 1) (fun w => ConeEvent (empirical (n + 1) w)) ≤
      probability p (n + 1) (fun w => StrictWrong weight (empirical (n + 1) w)) +
      probability p (n + 1) (fun w => ¬ValidOrder (empirical (n + 1) w)) at he
  linarith

theorem count_mean (p : QuintetVector) (hpsum : ∑ i, p i = 1)
    (n : ℕ) (i : Fin 15) :
    expectation p n (fun w => count n w i) = (n : ℝ) * p i := by
  classical
  induction n with
  | zero => simp [expectation, count]
  | succ n ih =>
    change (∑ j, p j * expectation p n
      (fun w => (if j = i then 1 else 0) + count n w i)) = _
    simp_rw [expectation_add, expectation_const p hpsum, ih, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hpsum]
    simp only [one_mul]
    have hsingle : (∑ j : Fin 15, p j * (if j = i then 1 else 0)) = p i := by
      simp
    rw [hsingle]
    push_cast
    ring

theorem count_second_moment (p : QuintetVector) (hpsum : ∑ i, p i = 1)
    (n : ℕ) (i : Fin 15) :
    expectation p n (fun w => (count n w i) ^ 2) =
      (n : ℝ) * p i * (1 - p i) + ((n : ℝ) * p i) ^ 2 := by
  classical
  induction n with
  | zero => simp [expectation, count]
  | succ n ih =>
    have hlocal (j : Fin 15) :
        expectation p n (fun w => ((if j = i then 1 else 0) + count n w i) ^ 2) =
          (n : ℝ) * p i * (1 - p i) + ((n : ℝ) * p i) ^ 2 +
          (2 * (if j = i then 1 else 0)) * ((n : ℝ) * p i) +
          (if j = i then 1 else 0) := by
      have hfun : (fun w : History n => ((if j = i then 1 else 0) + count n w i) ^ 2) =
          (fun w => (count n w i) ^ 2 +
            (2 * (if j = i then 1 else 0)) * count n w i +
            (if j = i then 1 else 0)) := by
        funext w
        split_ifs <;> ring
      rw [hfun, expectation_add, expectation_add, expectation_smul,
        expectation_const p hpsum, ih, count_mean p hpsum]
    change (∑ j, p j * expectation p n
      (fun w => ((if j = i then 1 else 0) + count n w i) ^ 2)) = _
    simp_rw [hlocal]
    have hfun (j : Fin 15) :
        p j * ((n : ℝ) * p i * (1 - p i) + ((n : ℝ) * p i) ^ 2 +
          (2 * (if j = i then 1 else 0)) * ((n : ℝ) * p i) +
          (if j = i then 1 else 0)) =
        p j * ((n : ℝ) * p i * (1 - p i) + ((n : ℝ) * p i) ^ 2) +
          (2 * (n : ℝ) * p i + 1) * (p j * (if j = i then 1 else 0)) := by ring
    simp_rw [hfun]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hpsum]
    simp only [one_mul]
    have hsingle : (∑ j : Fin 15, p j * (if j = i then 1 else 0)) = p i := by simp
    rw [hsingle]
    push_cast
    ring

theorem count_centered_second (p : QuintetVector) (hpsum : ∑ i, p i = 1)
    (n : ℕ) (i : Fin 15) :
    expectation p n (fun w => (count n w i - (n : ℝ) * p i) ^ 2) =
      (n : ℝ) * p i * (1 - p i) := by
  have hfun : (fun w : History n => (count n w i - (n : ℝ) * p i) ^ 2) =
      (fun w => (count n w i) ^ 2 +
        (-2 * (n : ℝ) * p i) * count n w i + ((n : ℝ) * p i) ^ 2) := by
    funext w
    ring
  rw [hfun, expectation_add, expectation_add, expectation_smul,
    expectation_const p hpsum, count_second_moment p hpsum, count_mean p hpsum]
  ring

theorem total_squared_error (p : QuintetVector) (hpsum : ∑ i, p i = 1) (n : ℕ) :
    expectation p n (squaredError p n) =
      (n : ℝ) * (1 - ∑ i : Fin 15, (p i) ^ 2) := by
  unfold squaredError
  rw [expectation_sum]
  simp_rw [count_centered_second p hpsum]
  calc
    (∑ i : Fin 15, (n : ℝ) * p i * (1 - p i)) =
        (n : ℝ) * ((∑ i, p i) - ∑ i, (p i) ^ 2) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hpsum]

theorem total_squared_error_le (p : QuintetVector) (hpsum : ∑ i, p i = 1) (n : ℕ) :
    expectation p n (squaredError p n) ≤ n := by
  rw [total_squared_error p hpsum]
  have hs : 0 ≤ ∑ i : Fin 15, (p i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Violating the strict population ordering costs squared count error.
The factor four avoids even a union bound over the fifteen categories. -/
theorem order_failure_energy (p : QuintetVector) {g : ℝ}
    (hg : 0 < g) (hgap : LevelGap p g) (n : ℕ) (hn : 0 < n)
    (w : History n) :
    ((n : ℝ) * g) ^ 2 * indicator (¬ValidOrder (empirical n w)) ≤
      4 * squaredError p n w := by
  classical
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnonneg : 0 ≤ squaredError p n w :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hv : ValidOrder (empirical n w)
  · simp [indicator, hv]
    positivity
  · have hbad : ∃ i j, level j < level i ∧ empirical n w i < empirical n w j := by
      simpa only [ValidOrder, not_forall, not_imp, not_le, exists_prop] using hv
    obtain ⟨i, j, hij, hcounts⟩ := hbad
    have hc : count n w i < count n w j :=
      (div_lt_div_iff_of_pos_right hnR).mp hcounts
    have hmean := mul_le_mul_of_nonneg_left (hgap i j hij) hnR.le
    have hdiff : (n : ℝ) * g <
        (count n w j - (n : ℝ) * p j) - (count n w i - (n : ℝ) * p i) := by
      nlinarith
    have hsq : ((n : ℝ) * g) ^ 2 ≤
        ((count n w j - (n : ℝ) * p j) - (count n w i - (n : ℝ) * p i)) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by exact (mul_nonneg hnR.le hg.le).trans hdiff.le)).2 hdiff.le
    have hi : (count n w i - (n : ℝ) * p i) ^ 2 ≤ squaredError p n w :=
      Finset.single_le_sum
        (fun k _ => sq_nonneg (count n w k - (n : ℝ) * p k)) (Finset.mem_univ i)
    have hj : (count n w j - (n : ℝ) * p j) ^ 2 ≤ squaredError p n w :=
      Finset.single_le_sum
        (fun k _ => sq_nonneg (count n w k - (n : ℝ) * p k)) (Finset.mem_univ j)
    rw [show indicator (¬ValidOrder (empirical n w)) = 1 by simp [indicator, hv]]
    nlinarith [sq_nonneg ((count n w i - (n : ℝ) * p i) +
      (count n w j - (n : ℝ) * p j))]

theorem finite_order_concentration (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {g : ℝ} (hg : 0 < g) (hgap : LevelGap p g)
    (n : ℕ) (hn : 0 < n) :
    probability p n (fun w => ¬ValidOrder (empirical n w)) ≤ 4 / ((n : ℝ) * g ^ 2) := by
  have he := expectation_mono p hp n (order_failure_energy p hg hgap n hn)
  rw [expectation_smul, expectation_smul] at he
  change ((n : ℝ) * g) ^ 2 *
      probability p n (fun w => ¬ValidOrder (empirical n w)) ≤
      4 * expectation p n (squaredError p n) at he
  have hs := total_squared_error_le p hpsum n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * g ^ 2)).2
  have hcancel : (n : ℝ) *
      (probability p n (fun w => ¬ValidOrder (empirical n w)) * ((n : ℝ) * g ^ 2)) ≤
      (n : ℝ) * 4 := by nlinarith
  exact (mul_le_mul_iff_right₀ hnR).mp hcancel

/-- A finite, full categorical-experiment failure bound; hence QR cannot be
consistent when q>0 and its population has positive separation between levels. -/
theorem finite_qr_error_lower (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {q g weight : ℝ}
    (hm : MiddleMass p q) (hq : q ≤ 1 / 3) (hg : 0 < g) (hgap : LevelGap p g)
    (n : ℕ)
    (hscore : ∀ f, ValidOrder f → ConeEvent f → StrictWrong weight f) :
    q / 3 - 4 / (((n + 1 : ℕ) : ℝ) * g ^ 2) ≤
      probability p (n + 1) (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  have hf := finite_failure_mass p hp hpsum hm hq n hscore
  have hc := finite_order_concentration p hp hpsum hg hgap (n + 1) (by omega)
  linarith

theorem explicit_positive_error (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {q g weight : ℝ}
    (hm : MiddleMass p q) (hq0 : 0 < q) (hq : q ≤ 1 / 3)
    (hg : 0 < g) (hgap : LevelGap p g) (n : ℕ)
    (hn : 24 ≤ (((n + 1 : ℕ) : ℝ) * g ^ 2) * q)
    (hscore : ∀ f, ValidOrder f → ConeEvent f → StrictWrong weight f) :
    q / 6 ≤ probability p (n + 1)
      (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  have hf := finite_qr_error_lower p hp hpsum hm hq hg hgap n hscore
  have hd : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) * g ^ 2) := by positivity
  have hdiv : 4 / (((n + 1 : ℕ) : ℝ) * g ^ 2) ≤ q / 6 := by
    apply (div_le_iff₀ hd).2
    nlinarith
  linarith

end QRInconsistency
