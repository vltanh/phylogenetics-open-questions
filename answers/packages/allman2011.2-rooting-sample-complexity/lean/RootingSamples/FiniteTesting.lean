import RootingSamples.Defs

open scoped BigOperators

namespace RootingSamples

variable {α : Type*} [Fintype α]

theorem affinity_nonneg {p q : α → ℝ} : 0 ≤ Affinity p q := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem affinity_le_one {p q : α → ℝ} (hp : Distribution p) (hq : Distribution q) :
    Affinity p q ≤ 1 := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hp.1 hq.1
  simpa [Affinity, hp.2, hq.2] using h

theorem bayes_nonneg {p q : α → ℝ} (hp : Distribution p) (hq : Distribution q) :
    0 ≤ BayesError p q := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun i _ => le_min (hp.1 i) (hq.1 i)
  · norm_num

theorem bayes_lower_affinity {p q : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) :
    Affinity p q ^ 2 / 4 ≤ BayesError p q := by
  let lo : α → ℝ := fun i => min (p i) (q i)
  let hi : α → ℝ := fun i => max (p i) (q i)
  have hlo : ∀ i, 0 ≤ lo i := fun i => le_min (hp.1 i) (hq.1 i)
  have hhi : ∀ i, 0 ≤ hi i := fun i => (hp.1 i).trans (le_max_left _ _)
  have hprod : ∀ i, (Real.sqrt (p i) * Real.sqrt (q i)) ^ 2 = lo i * hi i := by
    intro i
    rw [mul_pow, Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i)]
    rcases le_total (p i) (q i) with h | h
    · simp [lo, hi, min_eq_left h, max_eq_right h]
    · simp [lo, hi, min_eq_right h, max_eq_left h, mul_comm]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (R := ℝ) Finset.univ (r := fun i => Real.sqrt (p i) * Real.sqrt (q i))
    (f := lo) (g := hi) (fun i _ => hlo i) (fun i _ => hhi i)
    (fun i _ => (hprod i).le)
  have hsum : (∑ i, lo i) + (∑ i, hi i) = 2 := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i, (lo i + hi i) = ∑ i, (p i + q i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact min_add_max _ _
      _ = 2 := by rw [Finset.sum_add_distrib, hp.2, hq.2]; norm_num
  have hloSum : 0 ≤ ∑ i, lo i := Finset.sum_nonneg fun i _ => hlo i
  change (∑ i, Real.sqrt (p i) * Real.sqrt (q i)) ^ 2 / 4 ≤ (∑ i, lo i) / 2
  nlinarith [sq_nonneg (∑ i, lo i)]

theorem bayes_upper_affinity {p q : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) :
    BayesError p q ≤ Affinity p q / 2 := by
  have hpoint : ∀ i, min (p i) (q i) ≤ Real.sqrt (p i) * Real.sqrt (q i) := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg (p i))
      simpa [min_eq_left h, Real.mul_self_sqrt (hp.1 i)] using hm
    · have hm := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg (q i))
      simpa [min_eq_right h, Real.mul_self_sqrt (hq.1 i)] using hm
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hpoint i) (by norm_num)

theorem all_tests_lower {p q t : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) (ht : Test t) :
    BayesError p q ≤ WorstError p q t := by
  have hpoint : ∀ i, min (p i) (q i) ≤ p i * t i + q i * (1 - t i) := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · have hmul := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (ht i).2)
      rw [min_eq_left h]
      nlinarith
    · have hmul := mul_nonneg (sub_nonneg.mpr h) (ht i).1
      rw [min_eq_right h]
      nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpoint i
  rw [Finset.sum_add_distrib] at hsum
  have hl := le_max_left (LeftError p t) (RightError q t)
  have hr := le_max_right (LeftError p t) (RightError q t)
  change (∑ i, min (p i) (q i)) / 2 ≤ max (LeftError p t) (RightError q t)
  change (∑ i, min (p i) (q i)) ≤ LeftError p t + RightError q t at hsum
  linarith

theorem likelihood_is_test (p q : α → ℝ) : Test (likelihoodTest p q) := by
  intro i
  unfold likelihoodTest
  split_ifs <;> norm_num

theorem likelihood_point (p q : α → ℝ) (i : α) :
    p i * likelihoodTest p q i + q i * (1 - likelihoodTest p q i) =
      min (p i) (q i) := by
  unfold likelihoodTest
  split_ifs with h h'
  · simp [min_eq_left h.le]
  · simp [min_eq_right h'.le]
  · have heq : p i = q i := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
    rw [heq, min_self]
    ring

theorem likelihood_complement (p q : α → ℝ) (i : α) :
    likelihoodTest q p i = 1 - likelihoodTest p q i := by
  unfold likelihoodTest
  split_ifs <;> norm_num at * <;> linarith

theorem symmetric_likelihood_minimax {p q : α → ℝ} (e : α ≃ α)
    (he : ∀ i, e (e i) = i) (hq : ∀ i, q i = p (e i)) :
    WorstError p q (likelihoodTest p q) = BayesError p q := by
  have htest : ∀ i, likelihoodTest p q (e i) = 1 - likelihoodTest p q i := by
    intro i
    have hp' : p (e i) = q i := (hq i).symm
    have hq' : q (e i) = p i := by rw [hq, he]
    change (if p (e i) < q (e i) then 1 else if q (e i) < p (e i) then 0 else 1/2) = _
    rw [hp', hq']
    exact likelihood_complement p q i
  have hequal : LeftError p (likelihoodTest p q) = RightError q (likelihoodTest p q) := by
    unfold LeftError RightError
    rw [← e.sum_comp (fun i => p i * likelihoodTest p q i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [htest, ← hq i]
  have hsum : LeftError p (likelihoodTest p q) + RightError q (likelihoodTest p q) =
      2 * BayesError p q := by
    unfold LeftError RightError BayesError
    rw [← Finset.sum_add_distrib]
    simp_rw [likelihood_point]
    ring
  unfold WorstError
  rw [hequal, max_self]
  linarith

theorem sample_nonneg {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∀ (n : ℕ) (s : Sample α n), 0 ≤ sampleLaw p n s := by
  intro n
  induction n with
  | zero => intro s; norm_num [sampleLaw]
  | succ n ih =>
    intro s
    exact mul_nonneg (hp s.1) (ih s.2)

theorem sample_sum {p : α → ℝ} (hp : ∑ i, p i = 1) :
    ∀ n : ℕ, ∑ s, sampleLaw p n s = 1 := by
  intro n
  induction n with
  | zero => simp [Sample, sampleLaw] <;> rfl
  | succ n ih =>
    change (∑ s : α × Sample α n, p s.1 * sampleLaw p n s.2) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact hp

theorem sample_distribution {p : α → ℝ} (hp : Distribution p) (n : ℕ) :
    Distribution (sampleLaw p n) :=
  ⟨sample_nonneg hp.1 n, sample_sum hp.2 n⟩

theorem sample_affinity {p q : α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∀ n : ℕ, Affinity (sampleLaw p n) (sampleLaw q n) = Affinity p q ^ n := by
  intro n
  induction n with
  | zero => simp [Affinity, Sample, sampleLaw] <;> rfl
  | succ n ih =>
    change (∑ s : α × Sample α n,
      Real.sqrt (p s.1 * sampleLaw p n s.2) *
      Real.sqrt (q s.1 * sampleLaw q n s.2)) = _
    rw [Fintype.sum_prod_type]
    simp_rw [Real.sqrt_mul (hp _), Real.sqrt_mul (hq _)]
    have hfactor : (∑ a, ∑ s : Sample α n,
        (Real.sqrt (p a) * Real.sqrt (sampleLaw p n s)) *
        (Real.sqrt (q a) * Real.sqrt (sampleLaw q n s))) =
        Affinity p q * Affinity (sampleLaw p n) (sampleLaw q n) := by
      unfold Affinity
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [hfactor, ih, pow_succ]
    ring

theorem sample_swap_twice (e : α ≃ α) (he : ∀ i, e (e i) = i) :
    ∀ (n : ℕ) (s : Sample α n), sampleSwap e n (sampleSwap e n s) = s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rcases s with ⟨a, s⟩
    change (e (e a), sampleSwap e n (sampleSwap e n s)) = (a, s)
    rw [he, ih]

theorem sample_exchange {p q : α → ℝ} (e : α ≃ α) (hq : ∀ i, q i = p (e i)) :
    ∀ (n : ℕ) (s : Sample α n), sampleLaw q n s = sampleLaw p n (sampleSwap e n s) := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    change q s.1 * sampleLaw q n s.2 = p (e s.1) * sampleLaw p n (sampleSwap e n s.2)
    rw [hq, ih]

/-- The lower bound covers every randomized test on the complete ordered sample. -/
theorem sample_all_tests_lower {p q : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) (n : ℕ)
    (t : Sample α n → ℝ) (ht : Test t) :
    Affinity p q ^ (2 * n) / 4 ≤ WorstError (sampleLaw p n) (sampleLaw q n) t := by
  have h := (bayes_lower_affinity (sample_distribution hp n) (sample_distribution hq n)).trans
    (all_tests_lower (sample_distribution hp n) (sample_distribution hq n) ht)
  rw [sample_affinity hp.1 hq.1, ← pow_mul] at h
  simpa [Nat.mul_comm] using h

/-- An explicit test attains the upper bound in every symmetric finite experiment. -/
theorem sample_likelihood_bounds {p q : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) (e : α ≃ α)
    (he : ∀ i, e (e i) = i) (hex : ∀ i, q i = p (e i)) (n : ℕ) :
    Affinity p q ^ (2 * n) / 4 ≤
      WorstError (sampleLaw p n) (sampleLaw q n)
        (likelihoodTest (sampleLaw p n) (sampleLaw q n)) ∧
    WorstError (sampleLaw p n) (sampleLaw q n)
        (likelihoodTest (sampleLaw p n) (sampleLaw q n)) ≤ Affinity p q ^ n / 2 := by
  constructor
  · exact sample_all_tests_lower hp hq n _ (likelihood_is_test _ _)
  · rw [symmetric_likelihood_minimax (sampleSwap e n)
      (sample_swap_twice e he n) (sample_exchange e hex n)]
    have h := bayes_upper_affinity (sample_distribution hp n) (sample_distribution hq n)
    rwa [sample_affinity hp.1 hq.1] at h

end RootingSamples
