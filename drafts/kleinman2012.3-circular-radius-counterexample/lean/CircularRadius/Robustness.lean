module

public import CircularRadius.Defs

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

namespace CircularRadius

theorem dot_split_sum
    {P S : Type*} [Fintype P] (edges : Finset S)
    (a : P → ℝ) (b : S → P → ℝ) (w : S → ℝ) :
    (∑ p, a p * (∑ s ∈ edges, w s * b s p)) =
      ∑ s ∈ edges, w s * (∑ p, a p * b s p) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- A certificate at any radius, over the entire real parameter cone. -/
theorem finite_linear_gap
    {P S : Type*} [Fintype P] [DecidableEq S]
    (edges : Finset S) (a : P → ℝ) (b : S → P → ℝ)
    (w : S → ℝ) (d : P → ℝ) (m ε r : ℝ)
    (hm : 0 < m) (heps : ε < r * m)
    (hw : ∀ s ∈ edges, m ≤ w s)
    (herr : ∀ p, |d p - ∑ s ∈ edges, w s * b s p| ≤ ε)
    (hgap : ∀ s ∈ edges, 0 ≤ ∑ p, a p * b s p)
    (hnorm : 0 < l1 a)
    (hcertificate : r * l1 a ≤ signal edges b a) :
    0 < ∑ p, a p * d p := by
  unfold l1 at hnorm hcertificate
  unfold signal at hcertificate
  have hdecomp :
      (∑ p, a p * d p) =
        (∑ s ∈ edges, w s * (∑ p, a p * b s p)) +
        (∑ p, a p * (d p - ∑ s ∈ edges, w s * b s p)) := by
    rw [← dot_split_sum edges a b w]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hedge :
      m * (∑ s ∈ edges, ∑ p, a p * b s p) ≤
        ∑ s ∈ edges, w s * (∑ p, a p * b s p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    exact mul_le_mul_of_nonneg_right (hw s hs) (hgap s hs)
  have hone (p : P) :
      -ε * |a p| ≤ a p * (d p - ∑ s ∈ edges, w s * b s p) := by
    have habs :
        |a p * (d p - ∑ s ∈ edges, w s * b s p)| ≤ |a p| * ε := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (herr p) (abs_nonneg _)
    have hlower := neg_abs_le (a p * (d p - ∑ s ∈ edges, w s * b s p))
    nlinarith
  have hnoise :
      -ε * (∑ p, |a p|) ≤
        ∑ p, a p * (d p - ∑ s ∈ edges, w s * b s p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => hone p
  have hscaled := mul_le_mul_of_nonneg_left hcertificate (le_of_lt hm)
  have hpositive : 0 < (r * m - ε) * (∑ p, |a p|) :=
    mul_pos (sub_pos.mpr heps) hnorm
  nlinarith

theorem noiseDirection_abs (x : ℝ) : |noiseDirection x| = 1 := by
  unfold noiseDirection
  split_ifs <;> norm_num

theorem mul_noiseDirection (x : ℝ) : x * noiseDirection x = |x| := by
  by_cases h : 0 ≤ x
  · simp [noiseDirection, h, abs_of_nonneg h]
  · simp [noiseDirection, h, abs_of_neg (lt_of_not_ge h)]

/-- Exact threshold, including an explicit adversarial sign vector. This
statement concerns real coordinate errors, not a restricted metric domain. -/
theorem pair_radius_iff
    {P S : Type*} [Fintype P] [DecidableEq S]
    (edges : Finset S) (b : S → P → ℝ) (a : P → ℝ) (r : ℝ)
    (hgap : ∀ s ∈ edges, 0 ≤ ∑ p, a p * b s p)
    (hnorm : 0 < l1 a) :
    PairHasRadius edges b a r ↔ r * l1 a ≤ signal edges b a := by
  constructor
  · intro hsafety
    by_contra hcertificate
    have hlt : signal edges b a < r * l1 a := lt_of_not_ge hcertificate
    have hsignal : 0 ≤ signal edges b a := by
      unfold signal
      exact Finset.sum_nonneg fun s hs => hgap s hs
    let ε : ℝ := signal edges b a / l1 a
    have hε : 0 ≤ ε := div_nonneg hsignal (le_of_lt hnorm)
    have hεr : ε < r := (div_lt_iff₀ hnorm).2 hlt
    let d : P → ℝ := fun p =>
      (∑ s ∈ edges, b s p) - ε * noiseDirection (a p)
    have herr : ∀ p, |d p - ∑ s ∈ edges, (1 : ℝ) * b s p| ≤ ε := by
      intro p
      have heq : d p - (∑ s ∈ edges, (1 : ℝ) * b s p) =
          -ε * noiseDirection (a p) := by
        dsimp [d]
        simp only [one_mul]
        ring
      rw [heq, abs_mul, noiseDirection_abs, mul_one, abs_neg, abs_of_nonneg hε]
    have hpositive := hsafety (fun _ => 1) 1 ε d (by norm_num)
      (by intro s hs; norm_num) hε (by simpa using hεr) herr
    have hunit : (∑ p, a p * (∑ s ∈ edges, b s p)) = signal edges b a := by
      simpa [signal] using dot_split_sum edges a b (fun _ => 1)
    have hnoise : (∑ p, a p * (ε * noiseDirection (a p))) = ε * l1 a := by
      unfold l1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      calc
        a p * (ε * noiseDirection (a p)) = ε * (a p * noiseDirection (a p)) := by ring
        _ = ε * |a p| := by rw [mul_noiseDirection]
    have hvalue : (∑ p, a p * d p) = signal edges b a - ε * l1 a := by
      dsimp [d]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hunit, hnoise]
    have hcancel : ε * l1 a = signal edges b a :=
      div_mul_cancel₀ _ (ne_of_gt hnorm)
    rw [hvalue, hcancel, sub_self] at hpositive
    exact (lt_irrefl 0) hpositive
  · intro hcertificate w m ε d hm hw hε hsmall herr
    exact finite_linear_gap edges a b w d m ε r hm hsmall hw herr hgap hnorm hcertificate

/-- The finite-family characterization: admissible radii are precisely those
below every signal/L1 margin. All weights and error coordinates remain real. -/
theorem linear_radius_iff
    {I P S : Type*} [Fintype P] [DecidableEq S]
    (edges : I → Finset S) (b : S → P → ℝ) (a : I → P → ℝ) (r : ℝ)
    (hgap : ∀ i j : I, i ≠ j → ∀ s ∈ edges i,
      0 ≤ ∑ p, (a j p - a i p) * b s p)
    (hnorm : ∀ i j : I, i ≠ j → 0 < l1 (fun p => a j p - a i p)) :
    LinearHasRadius edges b a r ↔
      ∀ i j : I, i ≠ j →
        r * l1 (fun p => a j p - a i p) ≤
          signal (edges i) b (fun p => a j p - a i p) := by
  constructor
  · intro h i j hne
    apply (pair_radius_iff (edges i) b (fun p => a j p - a i p) r
      (hgap i j hne) (hnorm i j hne)).1
    intro w m ε d hm hw hε hsmall herr
    have hlt := h i w m ε d hm hw hε hsmall herr j (Ne.symm hne)
    simpa only [sub_mul, Finset.sum_sub_distrib] using sub_pos.mpr hlt
  · intro h i w m ε d hm hw hε hsmall herr j hne
    have hp := (pair_radius_iff (edges i) b (fun p => a j p - a i p) r
      (hgap i j (Ne.symm hne)) (hnorm i j (Ne.symm hne))).2 (h i j (Ne.symm hne))
    have hpositive := hp w m ε d hm hw hε hsmall herr
    simp only [sub_mul, Finset.sum_sub_distrib] at hpositive
    exact sub_pos.mp hpositive

theorem linear_radius_iff_ratios
    {I P S : Type*} [Fintype P] [DecidableEq S]
    (edges : I → Finset S) (b : S → P → ℝ) (a : I → P → ℝ) (r : ℝ)
    (hgap : ∀ i j : I, i ≠ j → ∀ s ∈ edges i,
      0 ≤ ∑ p, (a j p - a i p) * b s p)
    (hnorm : ∀ i j : I, i ≠ j → 0 < l1 (fun p => a j p - a i p)) :
    LinearHasRadius edges b a r ↔
      ∀ i j : I, i ≠ j → r ≤
        signal (edges i) b (fun p => a j p - a i p) /
          l1 (fun p => a j p - a i p) := by
  constructor
  · intro h i j hne
    exact (le_div_iff₀ (hnorm i j hne)).2
      ((linear_radius_iff edges b a r hgap hnorm).1 h i j hne)
  · intro h
    apply (linear_radius_iff edges b a r hgap hnorm).2
    intro i j hne
    exact (le_div_iff₀ (hnorm i j hne)).1 (h i j hne)

theorem certified_has_third_radius (a : Coefficients) (hc : Certified a) :
    HasRadius a (1 / 3) := by
  intro i w m ε d hm hw hε hsmall herr j hne
  obtain ⟨hg, hn, hs⟩ := hc i j (Ne.symm hne)
  have hgR : ∀ s ∈ system i,
      0 ≤ ∑ p : Coord, ((a j p - a i p : ℤ) : ℝ) * (cut s p : ℝ) := by
    intro s hmem
    have h := hg s hmem
    unfold gap at h
    exact_mod_cast h
  have hnR : 0 < l1 (fun p : Coord => ((a j p - a i p : ℤ) : ℝ)) := by
    unfold normDifference at hn
    unfold l1
    dsimp
    exact_mod_cast hn
  have hsR : l1 (fun p : Coord => ((a j p - a i p : ℤ) : ℝ)) ≤
      3 * signal (system i) (fun s p => (cut s p : ℝ))
        (fun p : Coord => ((a j p - a i p : ℤ) : ℝ)) := by
    unfold normDifference totalSignal gap at hs
    unfold l1 signal
    dsimp
    exact_mod_cast hs
  have hcertificate : (1 / 3 : ℝ) * l1 (fun p : Coord => ((a j p - a i p : ℤ) : ℝ)) ≤
      signal (system i) (fun s p => (cut s p : ℝ))
        (fun p : Coord => ((a j p - a i p : ℤ) : ℝ)) := by linarith
  have hpositive := finite_linear_gap (system i)
    (fun p : Coord => ((a j p - a i p : ℤ) : ℝ))
    (fun s p => (cut s p : ℝ)) w d m ε (1 / 3)
    hm hsmall hw herr hgR hnR hcertificate
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib] at hpositive
  unfold score
  exact div_lt_div_of_pos_right (sub_pos.mp hpositive) (by norm_num)

theorem score_of_sixth_integer_data (a : Coefficients) (i : SystemId) (d : Coord → ℤ) :
    score a i (fun p => (d p : ℝ) / 6) = (integerScore a i d : ℝ) / 48 := by
  simp only [score, integerScore, Int.cast_sum, Int.cast_mul]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  ring

theorem positive_scaling_preserves_strict_metric (d : Coord → ℤ) (k : ℝ)
    (hd : StrictMetricInt d) (hk : 0 < k) :
    StrictMetric (fun p => (d p : ℝ) / k) := by
  obtain ⟨hdiag, hsym, hpos, htriangle⟩ := hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simp [hdiag i]
  · intro i j
    change (d (i,j) : ℝ) / k = (d (j,i) : ℝ) / k
    rw [hsym i j]
  · intro i j hne
    apply div_pos _ hk
    exact_mod_cast hpos i j hne
  · intro i j l hij hjl hil
    have h : (d (i, l) : ℝ) < (d (i, j) : ℝ) + (d (j, l) : ℝ) := by
      exact_mod_cast htriangle i j l hij hjl hil
    simpa only [add_div] using div_lt_div_of_pos_right h hk

end CircularRadius
