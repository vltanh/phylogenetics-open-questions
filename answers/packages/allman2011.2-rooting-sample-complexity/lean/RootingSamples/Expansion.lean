import RootingSamples.Main

/-! Common-channel expansions with arbitrary exceptional laws.  These are full
finite experiments: the output alphabet need not have fifteen outcomes.  A
separate exact marginal transports tests back from the quintet experiment. -/

open scoped BigOperators

namespace RootingSamples

variable {α β : Type*} [Fintype α] [Fintype β]

theorem channel_distribution {p : α → ℝ} {K : α → β → ℝ}
    (hp : Distribution p) (hK : Channel K) : Distribution (channelLaw p K) := by
  constructor
  · intro b
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) ((hK a).1 b)
  · unfold channelLaw
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun a => (hK a).2, mul_one]
    exact hp.2

theorem contaminated_distribution {u v : β → ℝ} {q : ℝ}
    (hu : Distribution u) (hv : Distribution v) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    Distribution (contaminated q u v) := by
  constructor
  · intro b
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (hu.1 b))
      (mul_nonneg hq (hv.1 b))
  · unfold contaminated
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu.2, hv.2]
    ring

/-- A common channel cannot decrease Hellinger affinity. -/
theorem channel_affinity {p q : α → ℝ} {K : α → β → ℝ}
    (hp : Distribution p) (hq : Distribution q) (hK : Channel K) :
    Affinity p q ≤ Affinity (channelLaw p K) (channelLaw q K) := by
  have hpoint (b : β) :
      (∑ a, Real.sqrt (p a) * Real.sqrt (q a) * K a b) ≤
        Real.sqrt (channelLaw p K b) * Real.sqrt (channelLaw q K b) := by
    have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ
      (fun a => mul_nonneg (hp.1 a) ((hK a).1 b))
      (fun a => mul_nonneg (hq.1 a) ((hK a).1 b))
    have heq : (∑ a, Real.sqrt (p a) * Real.sqrt (q a) * K a b) =
        ∑ a, Real.sqrt (p a * K a b) * Real.sqrt (q a * K a b) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Real.sqrt_mul (hp.1 a), Real.sqrt_mul (hq.1 a)]
      calc
        Real.sqrt (p a) * Real.sqrt (q a) * K a b =
            Real.sqrt (p a) * Real.sqrt (q a) *
              (Real.sqrt (K a b) * Real.sqrt (K a b)) := by
                rw [Real.mul_self_sqrt ((hK a).1 b)]
        _ = _ := by ring
    rw [heq]
    exact hcs
  calc
    Affinity p q = ∑ a, ∑ b, Real.sqrt (p a) * Real.sqrt (q a) * K a b := by
      unfold Affinity
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum, (hK a).2, mul_one]
    _ = ∑ b, ∑ a, Real.sqrt (p a) * Real.sqrt (q a) * K a b := Finset.sum_comm
    _ ≤ Affinity (channelLaw p K) (channelLaw q K) :=
      Finset.sum_le_sum fun b _ => hpoint b

/-- Retaining a common subdistribution gives a one-locus affinity lower bound. -/
theorem dominated_affinity {p q u v : β → ℝ} {s : ℝ}
    (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, 0 ≤ q b) (hs : 0 ≤ s)
    (hu : ∀ b, s * p b ≤ u b) (hv : ∀ b, s * q b ≤ v b) :
    s * Affinity p q ≤ Affinity u v := by
  unfold Affinity
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  have hmul := mul_le_mul (Real.sqrt_le_sqrt (hu b)) (Real.sqrt_le_sqrt (hv b))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have heq : Real.sqrt (s * p b) * Real.sqrt (s * q b) =
      s * (Real.sqrt (p b) * Real.sqrt (q b)) := by
    rw [Real.sqrt_mul hs, Real.sqrt_mul hs]
    calc
      (Real.sqrt s * Real.sqrt (p b)) * (Real.sqrt s * Real.sqrt (q b)) =
          (Real.sqrt s * Real.sqrt s) * (Real.sqrt (p b) * Real.sqrt (q b)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hs]
  rwa [heq] at hmul

theorem contaminated_channel_affinity {p q : α → ℝ} {K : α → β → ℝ}
    {b₀ b₁ : β → ℝ} {δ : ℝ}
    (hp : Distribution p) (hq : Distribution q) (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) * Affinity p q ≤
      Affinity (contaminated δ (channelLaw p K) b₀)
        (contaminated δ (channelLaw q K) b₁) := by
  have hgood₀ := channel_distribution hp hK
  have hgood₁ := channel_distribution hq hK
  have hd := dominated_affinity hgood₀.1 hgood₁.1 (sub_nonneg.mpr hδ1)
    (fun b => le_add_of_nonneg_right (mul_nonneg hδ (hb₀.1 b)))
    (fun b => le_add_of_nonneg_right (mul_nonneg hδ (hb₁.1 b)))
  exact (mul_le_mul_of_nonneg_left (channel_affinity hp hq hK)
    (sub_nonneg.mpr hδ1)).trans hd

/-- The comparison survives arbitrary sample size and arbitrary randomized tests. -/
theorem channel_sample_lower {p q : α → ℝ} {K : α → β → ℝ}
    {b₀ b₁ : β → ℝ} {δ : ℝ}
    (hp : Distribution p) (hq : Distribution q) (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    ((1 - δ) * Affinity p q) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw p K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw q K) b₁) m) test := by
  have hu := contaminated_distribution (channel_distribution hp hK) hb₀ hδ hδ1
  have hv := contaminated_distribution (channel_distribution hq hK) hb₁ hδ hδ1
  have hbase : 0 ≤ (1 - δ) * Affinity p q :=
    mul_nonneg (sub_nonneg.mpr hδ1) affinity_nonneg
  have hpow := pow_le_pow_left₀ hbase
    (contaminated_channel_affinity hp hq hK hb₀ hb₁ hδ hδ1) (2 * m)
  exact (div_le_div_of_nonneg_right hpow (by norm_num)).trans
    (sample_all_tests_lower hu hv m test htest)

theorem marginal_expectation (π : β → α) (u : β → ℝ) (f : α → ℝ) :
    (∑ b, u b * f (π b)) = ∑ a, marginal π u a * f a := by
  classical
  symm
  unfold marginal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [ite_mul, eq_comm]

/-- Restriction transports every complete-sample statistic, not only single draws. -/
theorem sample_marginal_expectation (π : β → α) {u : β → ℝ} {p : α → ℝ}
    (hπ : ∀ a, marginal π u a = p a) :
    ∀ (m : ℕ) (f : Sample α m → ℝ),
      (∑ w, sampleLaw u m w * f (sampleMap π m w)) =
        ∑ v, sampleLaw p m v * f v := by
  intro m
  induction m with
  | zero =>
    intro f
    change PUnit → ℝ at f
    change (∑ _ : PUnit, (1 : ℝ) * f PUnit.unit) = ∑ v : PUnit, (1 : ℝ) * f v
    simp
  | succ m ih =>
    intro f
    change α × Sample α m → ℝ at f
    change (∑ w : β × Sample β m,
      (u w.1 * sampleLaw u m w.2) * f (π w.1, sampleMap π m w.2)) =
      ∑ v : α × Sample α m, (p v.1 * sampleLaw p m v.2) * f v
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    calc
      _ = ∑ b, u b * (∑ v : Sample α m, sampleLaw p m v * f (π b, v)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [ih (fun v => f (π b, v))]
      _ = _ := by
        rw [marginal_expectation π u (fun a => ∑ v, sampleLaw p m v * f (a, v))]
        simp only [hπ]

theorem sample_risk_lift (π : β → α) {u v : β → ℝ} {p q : α → ℝ}
    (hπp : ∀ a, marginal π u a = p a) (hπq : ∀ a, marginal π v a = q a)
    (m : ℕ) (test : Sample α m → ℝ) :
    WorstError (sampleLaw u m) (sampleLaw v m) (fun w => test (sampleMap π m w)) =
      WorstError (sampleLaw p m) (sampleLaw q m) test := by
  unfold WorstError LeftError RightError
  rw [sample_marginal_expectation π hπp m test,
    sample_marginal_expectation π hπq m (fun w => 1 - test w)]

theorem lifted_test (π : β → α) {m : ℕ} {test : Sample α m → ℝ}
    (htest : Test test) : Test (fun w => test (sampleMap π m w)) :=
  fun w => htest (sampleMap π m w)

/-- The actual bad-event cost is retained before the convenient uniform budget. -/
theorem expanded_root_lower {X Y r δ : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    ((1 - δ) * (1 - Signal X Y r / 24)) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test := by
  have hs := signal_bounds h
  have hbase : 0 ≤ (1 - δ) * (1 - Signal X Y r / 24) :=
    mul_nonneg (sub_nonneg.mpr hδ1) (by linarith)
  have hpow := pow_le_pow_left₀ hbase
    (mul_le_mul_of_nonneg_left (affinity_bounds h).1 (sub_nonneg.mpr hδ1)) (2 * m)
  exact (div_le_div_of_nonneg_right hpow (by norm_num)).trans
    (channel_sample_lower (left_distribution h) (right_distribution h) hK hb₀ hb₁
      hδ hδ1 m test htest)

theorem expanded_budget_lower {X Y r δ : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁)
    (hδ : 0 ≤ δ) (hbudget : δ ≤ Signal X Y r / 24)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    (1 - Signal X Y r / 12) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test := by
  have hs := signal_bounds h
  have hδ1 : δ ≤ 1 := by linarith
  have hbase : 0 ≤ 1 - Signal X Y r / 12 := by linarith
  have hcomp : 1 - Signal X Y r / 12 ≤
      (1 - δ) * (1 - Signal X Y r / 24) := by
    nlinarith [mul_nonneg hδ hs.1.le]
  have hpow := pow_le_pow_left₀ hbase hcomp (2 * m)
  exact (div_le_div_of_nonneg_right hpow (by norm_num)).trans
    (expanded_root_lower h hK hb₀ hb₁ hδ hδ1 m test htest)

/-- Restrict each complete expanded gene tree to one representative and the other four taxa. -/
theorem expanded_restriction_upper {X Y r : ℝ} (h : Valid X Y r)
    (π : β → Fin 15) {u v : β → ℝ}
    (hπp : ∀ a, marginal π u a = leftLaw X Y r a)
    (hπq : ∀ a, marginal π v a = rightLaw X Y r a) (m : ℕ) :
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => likelihoodTest (sampleLaw (leftLaw X Y r) m)
        (sampleLaw (rightLaw X Y r) m) (sampleMap π m w)) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  rw [sample_risk_lift π hπp hπq]
  exact root_sample_upper h m

end RootingSamples
