import RootingSamples.Expansion

/-! A branch-parameter-free signed-count test.  The full-data lower bounds remain
unchanged; this test is minimax for the projected ternary experiment, not asserted
to be the exact minimax test for the original or expanded full observations. -/

open scoped BigOperators

namespace RootingSamples

variable {α β : Type*} [Fintype α] [Fintype β]

theorem ternary_positive {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ i, 0 < ternaryLaw a b c i := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem sample_pos {p : α → ℝ} (hp : ∀ i, 0 < p i) :
    ∀ (m : ℕ) (w : Sample α m), 0 < sampleLaw p m w := by
  intro m
  induction m with
  | zero => intro w; norm_num [sampleLaw]
  | succ m ih => intro w; exact mul_pos (hp w.1) (ih w.2)

theorem ternary_log_ratio {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ (m : ℕ) (w : Sample (Fin 3) m),
      Real.log (sampleLaw (ternaryLaw a b c) m w) -
        Real.log (sampleLaw (ternaryLaw b a c) m w) =
      netScore m w * (Real.log a - Real.log b) := by
  have hp := ternary_positive ha hb hc
  have hq := ternary_positive hb ha hc
  have hcell (i : Fin 3) :
      Real.log (ternaryLaw a b c i) - Real.log (ternaryLaw b a c i) =
        signedValue i * (Real.log a - Real.log b) := by
    fin_cases i <;> norm_num [ternaryLaw, signedValue] <;> ring
  intro m
  induction m with
  | zero => intro w; simp [sampleLaw, netScore]
  | succ m ih =>
    intro w
    rcases w with ⟨i, w⟩
    change Real.log (ternaryLaw a b c i * sampleLaw (ternaryLaw a b c) m w) -
        Real.log (ternaryLaw b a c i * sampleLaw (ternaryLaw b a c) m w) =
      (signedValue i + netScore m w) * (Real.log a - Real.log b)
    rw [Real.log_mul (ne_of_gt (hp i)) (ne_of_gt (sample_pos hp m w)),
      Real.log_mul (ne_of_gt (hq i)) (ne_of_gt (sample_pos hq m w))]
    nlinarith [hcell i, ih w]

/-- The ternary likelihood rule has the same sign for every positive parameter choice. -/
theorem ternary_likelihood_sign {a b c : ℝ} (hb : 0 < b) (hab : b < a) (hc : 0 < c)
    (m : ℕ) (w : Sample (Fin 3) m) :
    likelihoodTest (sampleLaw (ternaryLaw a b c) m)
      (sampleLaw (ternaryLaw b a c) m) w = signTest m w := by
  have ha := hb.trans hab
  have hp := sample_pos (ternary_positive ha hb hc) m w
  have hq := sample_pos (ternary_positive hb ha hc) m w
  have hd : 0 < Real.log a - Real.log b := sub_pos.mpr (Real.log_lt_log hb hab)
  have hlog := ternary_log_ratio ha hb hc m w
  have hneg : sampleLaw (ternaryLaw a b c) m w < sampleLaw (ternaryLaw b a c) m w ↔
      netScore m w < 0 := by
    constructor
    · intro hlt
      have hl := Real.log_lt_log hp hlt
      have hn : netScore m w * (Real.log a - Real.log b) < 0 := by linarith
      by_contra hnonneg
      have hm := mul_nonneg (le_of_not_gt hnonneg) hd.le
      linarith
    · intro hn
      have hm := mul_neg_of_neg_of_pos hn hd
      apply (Real.log_lt_log_iff hp hq).mp
      linarith
  have hpos : sampleLaw (ternaryLaw b a c) m w < sampleLaw (ternaryLaw a b c) m w ↔
      0 < netScore m w := by
    constructor
    · intro hlt
      have hl := Real.log_lt_log hq hlt
      have hm : 0 < netScore m w * (Real.log a - Real.log b) := by linarith
      exact (mul_pos_iff_of_pos_right hd).mp hm
    · intro hn
      have hm := mul_pos hn hd
      apply (Real.log_lt_log_iff hq hp).mp
      linarith
  unfold likelihoodTest signTest
  rw [hneg, hpos]

theorem sign_is_test (m : ℕ) : Test (signTest m) := by
  intro w
  unfold signTest
  split_ifs <;> norm_num

theorem signed_cells {X Y r : ℝ} (h : Valid X Y r) :
    0 < 2 * Low X Y r ∧
      2 * Low X Y r < 2 * (Low X Y r + Gap X Y r) ∧
      0 < 1 - 4 * Low X Y r - 2 * Gap X Y r := by
  obtain ⟨hf, he, hu, hc, hca, hd, hcd⟩ := cell_bounds h
  rcases h with ⟨hX, hX1, hY, hY1, hr, hr1⟩
  have hk : 0 < X * Y := mul_pos hX hY
  have hk1 : X * Y ≤ 1 := by
    calc
      X * Y ≤ 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have hgap : 0 < Gap X Y r := by unfold Gap; positivity
  constructor
  · linarith
  constructor <;> linarith

theorem signed_left_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (signedLeft X Y r) := by
  obtain ⟨hb, hab, hc⟩ := signed_cells h
  constructor
  · exact fun i => (ternary_positive (hb.trans hab) hb hc i).le
  · norm_num [signedLeft, ternaryLaw, Fin.sum_univ_succ]
    <;> ring

theorem signed_right_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (signedRight X Y r) := by
  obtain ⟨hb, hab, hc⟩ := signed_cells h
  constructor
  · exact fun i => (ternary_positive hb (hb.trans hab) hc i).le
  · norm_num [signedRight, ternaryLaw, Fin.sum_univ_succ]
    <;> ring

theorem sign_marginal_left (X Y r : ℝ) (a : Fin 3) :
    marginal signProjection (leftLaw X Y r) a = signedLeft X Y r a := by
  classical
  fin_cases a <;>
    norm_num [marginal, signProjection, leftLaw, signedLeft, ternaryLaw, Fin.sum_univ_succ,
      Major, Common, Small, High, Low, Gap] <;> ring

theorem sign_marginal_right (X Y r : ℝ) (a : Fin 3) :
    marginal signProjection (rightLaw X Y r) a = signedRight X Y r a := by
  classical
  fin_cases a <;>
    norm_num [marginal, signProjection, rightLaw, rootSwap, leftLaw, signedRight, ternaryLaw,
      Fin.sum_univ_succ, Major, Common, Small, High, Low, Gap] <;> ring

theorem signedSwap_twice (i : Fin 3) : signedSwap (signedSwap i) = i := by
  fin_cases i <;> rfl

theorem signed_exchange (X Y r : ℝ) (i : Fin 3) :
    signedRight X Y r i = signedLeft X Y r (signedSwap i) := by
  fin_cases i <;> rfl

theorem signed_exact_affinity {X Y r : ℝ} (h : Valid X Y r) :
    Affinity (signedLeft X Y r) (signedRight X Y r) =
      1 - 2 * (Real.sqrt (Low X Y r + Gap X Y r) - Real.sqrt (Low X Y r)) ^ 2 := by
  obtain ⟨hb, hab, hc⟩ := signed_cells h
  have hlo : 0 ≤ Low X Y r := by linarith
  have hhi : 0 ≤ Low X Y r + Gap X Y r := by linarith
  have hscaled (a b : ℝ) :
      Real.sqrt (2 * a) * Real.sqrt (2 * b) = 2 * (Real.sqrt a * Real.sqrt b) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      (Real.sqrt 2 * Real.sqrt a) * (Real.sqrt 2 * Real.sqrt b) =
          (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt a * Real.sqrt b) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [Affinity, signedLeft, signedRight, ternaryLaw, Fin.sum_univ_succ]
  simp only [hscaled, Real.mul_self_sqrt hc.le]
  nlinarith [Real.sq_sqrt hlo, Real.sq_sqrt hhi]

theorem signed_affinity_upper {X Y r : ℝ} (h : Valid X Y r) :
    Affinity (signedLeft X Y r) (signedRight X Y r) ≤ 1 - Signal X Y r / 108 := by
  obtain ⟨hf, he, hu, hc, hca, hd, hcd⟩ := cell_bounds h
  have hk : 0 < X * Y := mul_pos h.1 h.2.2.1
  have hlo : 0 ≤ Low X Y r := by linarith
  let g := (Real.sqrt (Low X Y r + Gap X Y r) - Real.sqrt (Low X Y r)) ^ 2
  have hg : 0 ≤ g := sq_nonneg _
  have hgap := (sqrt_gap_bounds hlo hd).2
  change Gap X Y r ^ 2 ≤ 4 * (Low X Y r + Gap X Y r) * g at hgap
  have hupper := mul_nonneg
    (show 0 ≤ X * Y / 6 - (Low X Y r + Gap X Y r) by linarith) hg
  have hid := gap_signal_identity X Y r
  have hscaled : X * Y * (Signal X Y r / 108) ≤ X * Y * (2 * g) := by nlinarith
  have hdef := (mul_le_mul_left hk).mp hscaled
  rw [signed_exact_affinity h]
  change 1 - 2 * g ≤ 1 - Signal X Y r / 108
  linarith

/-- Uniform pointwise guarantee: this exact test does not use `X`, `Y` or `r`. -/
theorem signed_sample_upper {X Y r : ℝ} (h : Valid X Y r) (m : ℕ) :
    WorstError (sampleLaw (signedLeft X Y r) m) (sampleLaw (signedRight X Y r) m)
      (signTest m) ≤ (1 - Signal X Y r / 108) ^ m / 2 := by
  obtain ⟨hb, hab, hc⟩ := signed_cells h
  have heq : likelihoodTest (sampleLaw (signedLeft X Y r) m)
      (sampleLaw (signedRight X Y r) m) = signTest m := by
    funext w
    exact ternary_likelihood_sign hb hab hc m w
  have htest := (sample_likelihood_bounds (signed_left_distribution h)
    (signed_right_distribution h) signedSwap signedSwap_twice (signed_exchange X Y r) m).2
  rw [heq] at htest
  have hpow := pow_le_pow_left₀
    (affinity_nonneg (p := signedLeft X Y r) (q := signedRight X Y r))
    (signed_affinity_upper h) m
  exact htest.trans (div_le_div_of_nonneg_right hpow (by norm_num))

theorem parameter_free_root_upper {X Y r : ℝ} (h : Valid X Y r) (m : ℕ) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (fun w => signTest m (sampleMap signProjection m w)) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  rw [sample_risk_lift signProjection (sign_marginal_left X Y r) (sign_marginal_right X Y r)]
  exact signed_sample_upper h m

theorem parameter_free_expanded_upper {X Y r : ℝ} (h : Valid X Y r)
    (π : β → Fin 15) {u v : β → ℝ}
    (hπp : ∀ a, marginal π u a = leftLaw X Y r a)
    (hπq : ∀ a, marginal π v a = rightLaw X Y r a) (m : ℕ) :
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => signTest m (sampleMap signProjection m (sampleMap π m w))) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  rw [sample_risk_lift π hπp hπq]
  exact parameter_free_root_upper h m

/-- The two hypotheses may have different unknown nuisance lengths.  A common
signal lower bound gives one uniform guarantee for the same parameter-free test. -/
theorem parameter_free_unknown_upper {X₀ Y₀ r₀ X₁ Y₁ r₁ ε : ℝ}
    (h₀ : Valid X₀ Y₀ r₀) (h₁ : Valid X₁ Y₁ r₁)
    (hε₀ : ε ≤ Signal X₀ Y₀ r₀) (hε₁ : ε ≤ Signal X₁ Y₁ r₁)
    (π : β → Fin 15) {u v : β → ℝ}
    (hπp : ∀ a, marginal π u a = leftLaw X₀ Y₀ r₀ a)
    (hπq : ∀ a, marginal π v a = rightLaw X₁ Y₁ r₁ a) (m : ℕ) :
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => signTest m (sampleMap signProjection m (sampleMap π m w))) ≤
      (1 - ε / 108) ^ m / 2 := by
  let test : Sample (Fin 15) m → ℝ := fun w => signTest m (sampleMap signProjection m w)
  have hleft : LeftError (sampleLaw u m) (fun w => test (sampleMap π m w)) =
      LeftError (sampleLaw (leftLaw X₀ Y₀ r₀) m) test :=
    sample_marginal_expectation π hπp m test
  have hright : RightError (sampleLaw v m) (fun w => test (sampleMap π m w)) =
      RightError (sampleLaw (rightLaw X₁ Y₁ r₁) m) test :=
    sample_marginal_expectation π hπq m (fun w => 1 - test w)
  have hbound (X Y r : ℝ) (h : Valid X Y r) (hε : ε ≤ Signal X Y r) :
      (1 - Signal X Y r / 108) ^ m / 2 ≤ (1 - ε / 108) ^ m / 2 := by
    have hs := signal_bounds h
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - Signal X Y r / 108)
      (by linarith : 1 - Signal X Y r / 108 ≤ 1 - ε / 108) m
    exact div_le_div_of_nonneg_right hpow (by norm_num)
  have hL : LeftError (sampleLaw (leftLaw X₀ Y₀ r₀) m) test ≤
      (1 - ε / 108) ^ m / 2 :=
    (le_max_left _ _).trans ((parameter_free_root_upper h₀ m).trans
      (hbound X₀ Y₀ r₀ h₀ hε₀))
  have hR : RightError (sampleLaw (rightLaw X₁ Y₁ r₁) m) test ≤
      (1 - ε / 108) ^ m / 2 :=
    (le_max_right _ _).trans ((parameter_free_root_upper h₁ m).trans
      (hbound X₁ Y₁ r₁ h₁ hε₁))
  change max (LeftError (sampleLaw u m) (fun w => test (sampleMap π m w)))
    (RightError (sampleLaw v m) (fun w => test (sampleMap π m w))) ≤ _
  rw [hleft, hright]
  exact max_le hL hR

end RootingSamples
