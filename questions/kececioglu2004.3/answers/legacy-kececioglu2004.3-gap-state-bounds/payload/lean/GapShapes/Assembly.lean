module

public import GapShapes.Window
public import GapShapes.Moments

@[expose] public section

open scoped BigOperators

namespace GapShapes

/-- A finite, evaluable exponential-moment certificate. -/
def momentFactor (k : ℕ) (q b : ℝ) (L : ℕ) : ℝ :=
  b ^ L * (1 + (b - 1) * q ^ L) ^ k

theorem momentFactor_nonneg (k : ℕ) (q b : ℝ) (L : ℕ)
    (hq : 0 ≤ q) (hb : 1 ≤ b) : 0 ≤ momentFactor k q b L := by
  unfold momentFactor
  exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg
    (by have := mul_nonneg (sub_nonneg.mpr hb) (pow_nonneg hq L); linarith) _)

theorem missing_lastColumn {k N : ℕ} (ω : Fin N → GapColumn k) (L : ℕ) :
    missing (lastColumn ω) N L = missingOn (suffixIndices N L) ω := by
  ext i
  simpa only [missing, Finset.mem_filter, Finset.mem_univ, true_and] using
    (lastColumn_le_iff ω i L)

/-- The literal random-prefix law supplies the anchor-count moment bound. -/
theorem random_anchor_moment (k N L : ℕ) (hk : 0 < k) (hL : L ≤ N)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (b : ℝ) (hb : 1 ≤ b) :
    ((nonemptyColumnLaw k hk q hq0 hq1).iid N).expect
      (fun ω => b ^ (anchors (lastColumn ω)).card) ≤ momentFactor k q b L := by
  have hwindow (ω : Fin N → GapColumn k) :
      (anchors (lastColumn ω)).card ≤ (suffixIndices N L).card +
        (missingOn (suffixIndices N L) ω).card := by
    rw [suffixIndices_card N L hL, ← missing_lastColumn]
    exact anchor_window_bound (lastColumn ω) N L hL (lastColumn_bounded ω)
  have h := nonempty_prefix_moment k N hk q hq0 hq1 (suffixIndices N L)
    (fun ω => (anchors (lastColumn ω)).card) hb hwindow
  simpa [suffixIndices_card N L hL, momentFactor] using h

/-- A least covering power of two supplies the rounded certificate for every
positive row count. -/
theorem exists_dyadic_certificate (k : ℕ) (hk : 0 < k) :
    ∃ t : ℕ, k ≤ 2 ^ t ∧ 2 ^ t ≤ 2 * k := by
  have hlarge : k < 2 ^ k := Nat.lt_pow_self (by norm_num)
  have hex : ∃ t : ℕ, k ≤ 2 ^ t := ⟨k, hlarge.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases ht : Nat.find hex with
  | zero => simp only [pow_zero]; omega
  | succ n =>
      have hprev : ¬ k ≤ 2 ^ n := Nat.find_min hex (by rw [ht]; omega)
      rw [pow_succ]
      omega

/-- Every fixed gap probability below one admits a half-tail window length. -/
theorem exists_half_tail_certificate (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ h : ℕ, q ^ h ≤ (1 / 2 : ℝ) := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hev : ∀ᶠ h : ℕ in Filter.atTop, q ^ h < (1 / 2 : ℝ) :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨h, hh⟩ := hev.exists
  exact ⟨h, hh.le⟩

/-- A finite dyadic certificate is uniform in prefix length.  Short prefixes
use the deterministic column bound instead of an unavailable suffix. -/
theorem random_anchor_moment_uniform (k N h t : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hhalf : q ^ h ≤ (1 / 2 : ℝ)) (hkt : k ≤ 2 ^ t)
    (b : ℝ) (hb : 1 ≤ b) :
    ((nonemptyColumnLaw k hk q hq0 hq1).iid N).expect
      (fun ω => b ^ (anchors (lastColumn ω)).card) ≤
        b ^ (h * t) * Real.exp (b - 1) := by
  let μ := (nonemptyColumnLaw k hk q hq0 hq1).iid N
  by_cases hL : h * t ≤ N
  · have htail := dyadic_tail_certificate k h t hq0 hhalf hkt
    exact (random_anchor_moment k N (h * t) hk hL q hq0 hq1 b hb).trans
      (mul_le_mul_of_nonneg_left
        (binomial_bound_exp k hb (pow_nonneg hq0 _) htail)
        (pow_nonneg (by linarith) _))
  · have hN : N ≤ h * t := by omega
    calc
      μ.expect (fun ω => b ^ (anchors (lastColumn ω)).card) ≤
          μ.expect (fun _ => b ^ (h * t)) := by
        apply μ.expect_mono
        intro ω
        exact pow_le_pow_right₀ hb
          ((anchor_prefix_bound (lastColumn ω) N (lastColumn_bounded ω)).trans hN)
      _ = b ^ (h * t) := μ.expect_const _
      _ ≤ b ^ (h * t) * Real.exp (b - 1) :=
        le_mul_of_one_le_right (pow_nonneg (by linarith) _)
          (Real.one_le_exp (sub_nonneg.mpr hb))

/-- The rounded dyadic certificate has an explicit polynomial bound in the
number of rows, for every fixed natural moment order and gap parameter. -/
theorem random_anchor_moment_polynomial (k N h t p : ℕ) (hk : 0 < k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hhalf : q ^ h ≤ (1 / 2 : ℝ))
    (hkt : k ≤ 2 ^ t) (htk : 2 ^ t ≤ 2 * k) :
    ((nonemptyColumnLaw k hk q hq0 hq1).iid N).expect
      (fun ω => ((3 : ℝ) ^ p) ^ (anchors (lastColumn ω)).card) ≤
        (2 * (k : ℝ)) ^ (2 * h * p) * Real.exp ((3 : ℝ) ^ p - 1) := by
  have hcast : (2 : ℝ) ^ t ≤ 2 * (k : ℝ) := by exact_mod_cast htk
  have hpower : ((3 : ℝ) ^ p) ^ (h * t) ≤
      (2 * (k : ℝ)) ^ (2 * h * p) := by
    calc
      ((3 : ℝ) ^ p) ^ (h * t) = (3 : ℝ) ^ (p * (h * t)) :=
        (pow_mul _ _ _).symm
      _ ≤ (4 : ℝ) ^ (p * (h * t)) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((2 : ℝ) ^ t) ^ (2 * h * p) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
        simp only [← pow_mul]
        congr 1
        ring
      _ ≤ (2 * (k : ℝ)) ^ (2 * h * p) :=
        pow_le_pow_left₀ (by positivity) hcast _
  exact (random_anchor_moment_uniform k N h t hk q hq0 hq1 hhalf hkt
    ((3 : ℝ) ^ p) (one_le_pow₀ (by norm_num))).trans
      (mul_le_mul_of_nonneg_right hpower (Real.exp_pos _).le)

/-- Every natural moment of the exact raw state count has an explicit bound.
The profiles are independent; rows within a column are correctly conditioned
and need not be independent. -/
theorem random_shape_moment (k l M N L H p : ℕ)
    (hk : 0 < k) (hl : 0 < l) (hL : L ≤ M) (hH : H ≤ N)
    (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y + 1 ≤ x * y) :
    (((nonemptyColumnLaw k hk q hq0 hq1).iid M).prod
      ((nonemptyColumnLaw l hl r hr0 hr1).iid N)).expect
        (fun ω => (stateCount (lastColumn ω.1) (lastColumn ω.2) : ℝ) ^ p) ≤
      momentFactor k q (x ^ p) L * momentFactor l r (y ^ p) H := by
  let μ := (nonemptyColumnLaw k hk q hq0 hq1).iid M
  let ν := (nonemptyColumnLaw l hl r hr0 hr1).iid N
  let f := fun ω : Fin M → GapColumn k => (x ^ p) ^ (anchors (lastColumn ω)).card
  let g := fun ω : Fin N → GapColumn l => (y ^ p) ^ (anchors (lastColumn ω)).card
  have hp (ω : (Fin M → GapColumn k) × (Fin N → GapColumn l)) :
      (stateCount (lastColumn ω.1) (lastColumn ω.2) : ℝ) ^ p ≤ f ω.1 * g ω.2 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
      (delannoy (anchors (lastColumn ω.1)).card (anchors (lastColumn ω.2)).card : ℝ))
      (delannoy_le_product (anchors (lastColumn ω.1)).card
        (anchors (lastColumn ω.2)).card x y hx hy hxy) p
    simpa [stateCount, f, g, mul_pow, ← pow_mul, Nat.mul_comm] using h
  have hf := random_anchor_moment k M L hk hL q hq0 hq1 (x ^ p) (one_le_pow₀ hx)
  have hg := random_anchor_moment l N H hl hH r hr0 hr1 (y ^ p) (one_le_pow₀ hy)
  have hg0 : 0 ≤ ν.expect g := by
    unfold FiniteLaw.expect
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (ν.weight_nonneg ω)
      (pow_nonneg (pow_nonneg (by linarith) _) _)
  calc
    (μ.prod ν).expect (fun ω =>
        (stateCount (lastColumn ω.1) (lastColumn ω.2) : ℝ) ^ p) ≤
        (μ.prod ν).expect (fun ω => f ω.1 * g ω.2) := (μ.prod ν).expect_mono hp
    _ = μ.expect f * ν.expect g := μ.expect_prod ν f g
    _ ≤ momentFactor k q (x ^ p) L * momentFactor l r (y ^ p) H :=
      mul_le_mul hf hg hg0 (momentFactor_nonneg _ _ _ _ hq0 (one_le_pow₀ hx))

/-- Every fixed natural moment of the raw shape count has a polynomial row
bound, uniformly over both prefix lengths, with explicit finite certificates. -/
theorem random_shape_moment_polynomial (k l M N h g t u p : ℕ)
    (hk : 0 < k) (hl : 0 < l)
    (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hhalf : q ^ h ≤ (1 / 2 : ℝ)) (ghalf : r ^ g ≤ (1 / 2 : ℝ))
    (hkt : k ≤ 2 ^ t) (htk : 2 ^ t ≤ 2 * k)
    (hlu : l ≤ 2 ^ u) (hul : 2 ^ u ≤ 2 * l) :
    (((nonemptyColumnLaw k hk q hq0 hq1).iid M).prod
      ((nonemptyColumnLaw l hl r hr0 hr1).iid N)).expect
        (fun ω => (stateCount (lastColumn ω.1) (lastColumn ω.2) : ℝ) ^ p) ≤
      (2 * (k : ℝ)) ^ (2 * h * p) * (2 * (l : ℝ)) ^ (2 * g * p) *
        Real.exp (2 * ((3 : ℝ) ^ p - 1)) := by
  let μ := (nonemptyColumnLaw k hk q hq0 hq1).iid M
  let ν := (nonemptyColumnLaw l hl r hr0 hr1).iid N
  let fa := fun ω : Fin M → GapColumn k =>
    ((3 : ℝ) ^ p) ^ (anchors (lastColumn ω)).card
  let fb := fun ω : Fin N → GapColumn l =>
    ((3 : ℝ) ^ p) ^ (anchors (lastColumn ω)).card
  have hp (ω : (Fin M → GapColumn k) × (Fin N → GapColumn l)) :
      (stateCount (lastColumn ω.1) (lastColumn ω.2) : ℝ) ^ p ≤ fa ω.1 * fb ω.2 := by
    have hd := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
      (delannoy (anchors (lastColumn ω.1)).card (anchors (lastColumn ω.2)).card : ℝ))
      (delannoy_le_product (anchors (lastColumn ω.1)).card
        (anchors (lastColumn ω.2)).card 3 3 (by norm_num) (by norm_num)
        (by norm_num)) p
    simpa [stateCount, fa, fb, mul_pow, ← pow_mul, Nat.mul_comm] using hd
  have ha := random_anchor_moment_polynomial k M h t p hk q hq0 hq1 hhalf hkt htk
  have hb := random_anchor_moment_polynomial l N g u p hl r hr0 hr1 ghalf hlu hul
  have hb0 : 0 ≤ ν.expect fb := ν.expect_nonneg fun ω => by
    exact pow_nonneg (pow_nonneg (by norm_num) p) _
  have hexp : Real.exp (2 * ((3 : ℝ) ^ p - 1)) =
      Real.exp ((3 : ℝ) ^ p - 1) * Real.exp ((3 : ℝ) ^ p - 1) := by
    rw [two_mul, Real.exp_add]
  calc
    (μ.prod ν).expect (fun ω =>
        (stateCount (lastColumn ω.1) (lastColumn ω.2) : ℝ) ^ p) ≤
        (μ.prod ν).expect (fun ω => fa ω.1 * fb ω.2) := (μ.prod ν).expect_mono hp
    _ = μ.expect fa * ν.expect fb := μ.expect_prod ν fa fb
    _ ≤ ((2 * (k : ℝ)) ^ (2 * h * p) * Real.exp ((3 : ℝ) ^ p - 1)) *
        ((2 * (l : ℝ)) ^ (2 * g * p) * Real.exp ((3 : ℝ) ^ p - 1)) :=
      mul_le_mul ha hb hb0 (mul_nonneg (by positivity) (Real.exp_pos _).le)
    _ = (2 * (k : ℝ)) ^ (2 * h * p) * (2 * (l : ℝ)) ^ (2 * g * p) *
        Real.exp (2 * ((3 : ℝ) ^ p - 1)) := by
      rw [hexp]
      ring

/-- The same certificate applies to every sublist retained by sound pruning;
the inequality only uses that pruning removes states. -/
theorem pruned_shape_moment (k l M N L H p : ℕ)
    (hk : 0 < k) (hl : 0 < l) (hL : L ≤ M) (hH : H ≤ N)
    (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y + 1 ≤ x * y)
    (retained : (Fin M → GapColumn k) × (Fin N → GapColumn l) → ℕ)
    (hretained : ∀ ω, retained ω ≤ stateCount (lastColumn ω.1) (lastColumn ω.2)) :
    (((nonemptyColumnLaw k hk q hq0 hq1).iid M).prod
      ((nonemptyColumnLaw l hl r hr0 hr1).iid N)).expect
        (fun ω => (retained ω : ℝ) ^ p) ≤
      momentFactor k q (x ^ p) L * momentFactor l r (y ^ p) H := by
  apply le_trans ?_ (random_shape_moment k l M N L H p hk hl hL hH
    q r hq0 hq1 hr0 hr1 x y hx hy hxy)
  apply FiniteLaw.expect_mono
  intro ω
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hretained ω) p

end GapShapes
