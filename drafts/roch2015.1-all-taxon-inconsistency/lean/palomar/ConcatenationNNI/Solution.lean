module

public import ConcatenationNNI.Main

/-! Exact-statement solution wrappers. Source reviewed; uncompiled. -/

@[expose] public section

noncomputable section
namespace ConcatenationNNIChallenge
open ConcatenationNNI

/-- Lemma 2.1. -/
theorem stats_eq_enumeration (T : Tree) (p q : ℝ) :
    stats T p q = sumStats (data T p q) := by
  exact @ConcatenationNNI.stats_eq_enumeration T p q

/-- Lemma 2.1. -/
theorem stats_mass (T : Tree) (p q : ℝ) :
    mass (stats T p q) = (p+q) ^ leaves T := by
  exact @ConcatenationNNI.stats_mass T p q

/-- Lemma 2.1. -/
theorem bernoulli_mass (T : Tree) (p : ℝ) :
    mass (sumStats (data T p (1-p))) = 1 := by
  exact @ConcatenationNNI.bernoulli_mass T p

/-- Lemma 2.2. -/
theorem nni_stats_identity (A B C D : Stats) :
    (mergeStats (mergeStats A C) (mergeStats B D)).mean -
      (mergeStats (mergeStats A B) (mergeStats C D)).mean =
    (A.a * D.b - A.b * D.a) * (B.a * C.b - B.b * C.a) := by
  exact @ConcatenationNNI.nni_stats_identity A B C D

/-- Lemma 2.2. -/
theorem nni_enumeration_identity (A B C D : Tree) (p q : ℝ) :
    (sumStats (data (AC_BD A B C D) p q)).mean -
      (sumStats (data (AB_CD A B C D) p q)).mean =
    ((stats A p q).a * (stats D p q).b - (stats A p q).b * (stats D p q).a) *
      ((stats B p q).a * (stats C p q).b - (stats B p q).b * (stats C p q).a) := by
  exact @ConcatenationNNI.nni_enumeration_identity A B C D p q

/-- Section 3 definitions. -/
theorem profile_matches_stats (T : Tree) (p q : ℝ) :
    (stats T p q).a = q * (profile T p q).A ∧
    (stats T p q).b = p * (profile T p q).B ∧
    (stats T p q).c = (profile T p q).C := by
  exact @ConcatenationNNI.profile_matches_stats T p q

/-- Theorem 3.1. -/
theorem bernoulli_gap_factorization (C D : Tree) (p : ℝ) :
    bernoulliGap C D p = p^2 * (1-p)^2 *
      ((profile C p (1-p)).A - (profile C p (1-p)).B) *
      ((profile D p (1-p)).A - (profile D p (1-p)).B) := by
  exact @ConcatenationNNI.bernoulli_gap_factorization C D p

/-- Theorem 3.1. -/
theorem bernoulli_gap_positive (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hhalf : p ≠ 1/2) :
    0 < bernoulliGap C D p := by
  exact @ConcatenationNNI.bernoulli_gap_positive C D hC hD p hp hp1 hhalf

/-- Theorem 3.1. -/
theorem bernoulli_gap_half (C D : Tree) : bernoulliGap C D (1/2) = 0 := by
  exact @ConcatenationNNI.bernoulli_gap_half C D

/-- Lemma 3.2. -/
theorem profile_nonneg (T : Tree) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ (profile T p q).A ∧ 0 ≤ (profile T p q).B ∧ 0 ≤ (profile T p q).C := by
  exact @ConcatenationNNI.profile_nonneg T p q hp hq

/-- Lemma 3.2. -/
theorem profile_singletons_pos (T : Tree) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (profile T p q).A ∧ 0 < (profile T p q).B := by
  exact @ConcatenationNNI.profile_singletons_pos T p q hp hq

/-- Lemma 3.2. -/
theorem profile_order (T : Tree) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≤ q) :
    (profile T p q).B ≤ (profile T p q).A := by
  exact @ConcatenationNNI.profile_order T p q hp hq hpq

/-- Lemma 3.2. -/
theorem profile_order_strict (T : Tree) (hT : T ≠ .tip) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p < q) :
    (profile T p q).B < (profile T p q).A := by
  exact @ConcatenationNNI.profile_order_strict T hT p q hp hq hpq

/-- Lemma 3.2. -/
theorem profile_swap (T : Tree) (p q : ℝ) :
    (profile T q p).A = (profile T p q).B ∧
    (profile T q p).B = (profile T p q).A ∧
    (profile T q p).C = (profile T p q).C := by
  exact @ConcatenationNNI.profile_swap T p q

/-- Theorem 4.1. -/
theorem gapDensity_nonneg (C D : Tree) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ gapDensity C D p := by
  exact @ConcatenationNNI.gapDensity_nonneg C D p hp

/-- Theorem 4.1. -/
theorem firstOrderGap_as_expectation (C D : Tree) :
    firstOrderGap C D = ∫ p in (0 : ℝ)..1, bernoulliGap C D p / (2*p*(1-p)) := by
  exact @ConcatenationNNI.firstOrderGap_as_expectation C D

/-- Theorem 4.1. -/
theorem firstOrderGap_pos (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip) :
    0 < firstOrderGap C D := by
  exact @ConcatenationNNI.firstOrderGap_pos C D hC hD

/-- Theorem 4.1. -/
theorem firstOrderGap_pos_iff (C D : Tree) :
    0 < firstOrderGap C D ↔ C ≠ .tip ∧ D ≠ .tip := by
  exact @ConcatenationNNI.firstOrderGap_pos_iff C D

/-- Corollary 4.2. -/
theorem all_taxon_certificate {n : ℕ} (hn : 6 ≤ n) :
    ∃ C D : Tree, leaves (worse C D) = n ∧ leaves (better C D) = n ∧
      0 < firstOrderGap C D := by
  exact @ConcatenationNNI.all_taxon_certificate n hn

/-- Lemma 4.3. -/
theorem profile_normalized (T : Tree) {p q : ℝ} (hpq : p + q = 1) :
    q * (profile T p q).A + p * (profile T p q).B + (profile T p q).C = 1 := by
  exact @ConcatenationNNI.profile_normalized T p q hpq

/-- Lemma 4.3. -/
theorem profile_excess_nonneg (T : Tree) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (horder : p ≤ q) :
    0 ≤ 2 * p * q * ((profile T p q).A - (profile T p q).B) -
      (q - p) * (profile T p q).C := by
  exact @ConcatenationNNI.profile_excess_nonneg T p q hp hq hpq horder

/-- Lemma 4.3. -/
theorem profile_difference_lower (T : Tree) (hT : T ≠ .tip) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (horder : p ≤ q) :
    q - p ≤ (profile T p q).A - (profile T p q).B := by
  exact @ConcatenationNNI.profile_difference_lower T hT p q hp hq hpq horder

/-- Theorem 4.4(a). -/
theorem gapDensity_uniform_lower (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p * (1 - p) / 2 * (1 - 2 * p)^2 ≤ gapDensity C D p := by
  exact @ConcatenationNNI.gapDensity_uniform_lower C D hC hD p hp

/-- Theorem 4.4 proof. -/
theorem baseline_integral :
    (∫ p in (0 : ℝ)..1, p * (1-p) / 2 * (1-2*p)^2) = 1/60 := by
  exact @ConcatenationNNI.baseline_integral

/-- Theorem 4.4(b). -/
theorem firstOrderGap_ge_one_sixtieth (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip) :
    (1 : ℝ) / 60 ≤ firstOrderGap C D := by
  exact @ConcatenationNNI.firstOrderGap_ge_one_sixtieth C D hC hD

/-- Theorem 4.4(b), sharpness. -/
theorem cherries_firstOrderGap :
    firstOrderGap (.join .tip .tip) (.join .tip .tip) = (1 : ℝ) / 60 := by
  exact @ConcatenationNNI.cherries_firstOrderGap

/-- Theorem 4.4(c). -/
theorem all_taxon_uniform_certificate {n : ℕ} (hn : 6 ≤ n) :
    ∃ C D : Tree, leaves (worse C D) = n ∧ leaves (better C D) = n ∧
      (1 : ℝ)/60 ≤ firstOrderGap C D := by
  exact @ConcatenationNNI.all_taxon_uniform_certificate n hn

/-- Lemma 5.1. -/
theorem same_trial_separation (n r c PZ PY nu LZ LY : ℝ)
    (hc : 0 < c) (hr : 1 < r) (hPZ : 0 < PZ) (hq : PZ/c < 1)
    (hlo : -PZ * Real.log (PZ / ((r-1)*c)) - nu*n*Real.log r ≤ LZ)
    (hup : LY ≤ -PY * Real.log ((PZ/c)/(r-1)) - 2*n*Real.log (1-PZ/c)) :
    -(PZ-PY)*Real.log (PZ/((r-1)*c)) + 2*n*Real.log (1-PZ/c) -
      nu*n*Real.log r ≤ LZ-LY := by
  exact @ConcatenationNNI.same_trial_separation n r c PZ PY nu LZ LY hc hr hPZ hq hlo hup

/-- Theorem 5.2. -/
theorem likelihood_gap_lower_bound
    (n r c PZ PY nu LZ LY theta g M V : ℝ)
    (hn : 0 ≤ n) (hr : 2 ≤ r) (hc : 1/2 ≤ c)
    (htheta : 0 < theta) (hg : 0 < g) (hM : 0 < M) (hV : 0 ≤ V)
    (hPZ : 0 < PZ) (hscore : PZ ≤ M*theta)
    (hgap : g*theta ≤ PZ-PY) (hnu : nu ≤ V*theta)
    (hsmall : 2*M*theta ≤ 1/2)
    (hlo : -PZ * Real.log (PZ / ((r-1)*c)) - nu*n*Real.log r ≤ LZ)
    (hup : LY ≤ -PY * Real.log ((PZ/c)/(r-1)) - 2*n*Real.log (1-PZ/c)) :
    theta * (g*Real.log (1/(2*M*theta)) - 8*n*M - V*n*Real.log r) ≤ LZ-LY := by
  exact @ConcatenationNNI.likelihood_gap_lower_bound n r c PZ PY nu LZ LY theta g M V hn hr hc htheta hg hM hV hPZ hscore hgap hnu hsmall hlo hup

/-- Theorem 5.2, strict form. -/
theorem strict_likelihood_from_bounds
    (n r c PZ PY nu LZ LY theta g M V : ℝ)
    (hn : 0 ≤ n) (hr : 2 ≤ r) (hc : 1/2 ≤ c)
    (htheta : 0 < theta) (hg : 0 < g) (hM : 0 < M) (hV : 0 ≤ V)
    (hPZ : 0 < PZ) (hscore : PZ ≤ M*theta)
    (hgap : g*theta ≤ PZ-PY) (hnu : nu ≤ V*theta)
    (hsmall : 2*M*theta ≤ 1/2)
    (hlo : -PZ * Real.log (PZ / ((r-1)*c)) - nu*n*Real.log r ≤ LZ)
    (hup : LY ≤ -PY * Real.log ((PZ/c)/(r-1)) - 2*n*Real.log (1-PZ/c))
    (hthreshold : 8*n*M + V*n*Real.log r < g*Real.log (1/(2*M*theta))) :
    LY < LZ := by
  exact @ConcatenationNNI.strict_likelihood_from_bounds n r c PZ PY nu LZ LY theta g M V hn hr hc htheta hg hM hV hPZ hscore hgap hnu hsmall hlo hup hthreshold

end ConcatenationNNIChallenge
