import HaarCorrection.Main

namespace HaarCorrectionChallenge

open HaarCorrection

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Lemma 2.1, inequality. Source-reviewed, uncompiled proof draft. -/
theorem product_le_chain {f : ℕ → ℝ}
    (hf : ∀ k, 1 ≤ k → 0 < f k)
    (hm : ∀ a b, 1 ≤ a → a < b → f a < f b) (t : Tree) :
    treeProduct f t ≤ chain f (forks t) := by
  exact HaarCorrection.product_le_chain hf hm t

/-- Lemma 2.1, equality cases. Source-reviewed, uncompiled proof draft. -/
theorem product_eq_chain_iff {f : ℕ → ℝ}
    (hf : ∀ k, 1 ≤ k → 0 < f k)
    (hm : ∀ a b, 1 ≤ a → a < b → f a < f b) (t : Tree) :
    treeProduct f t = chain f (forks t) ↔ Caterpillar t := by
  exact HaarCorrection.product_eq_chain_iff hf hm t

/-- Lemma 2.2, positivity. Source-reviewed, uncompiled proof draft. -/
theorem factor_pos (k : ℕ) (hk : 1 ≤ k) : 0 < factor k := by
  exact HaarCorrection.factor_pos k hk

/-- Lemma 2.2, monotonicity. Source-reviewed, uncompiled proof draft. -/
theorem factor_strict (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) : factor a < factor b := by
  exact HaarCorrection.factor_strict a b ha hab

/-- Theorem 2.3, likelihood identity. Source-reviewed, uncompiled proof draft. -/
theorem likelihood_ratio (t : Tree) :
    yule t / haar t = normalizer (forks t) * treeProduct factor t := by
  exact HaarCorrection.likelihood_ratio t

/-- Theorem 2.3, sharp upper bound. Source-reviewed, uncompiled proof draft. -/
theorem likelihood_le_envelope (t : Tree) :
    yule t / haar t ≤ envelope (forks t) := by
  exact HaarCorrection.likelihood_le_envelope t

/-- Theorem 2.3, equality classification. Source-reviewed, uncompiled proof draft. -/
theorem likelihood_eq_envelope_iff (t : Tree) :
    yule t / haar t = envelope (forks t) ↔ Caterpillar t := by
  exact HaarCorrection.likelihood_eq_envelope_iff t

/-- Theorem 2.3, closed envelope. Source-reviewed, uncompiled proof draft. -/
theorem envelope_formula (N : ℕ) :
    envelope N = (2 : ℝ) ^ N * mersenne N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ)) := by
  exact HaarCorrection.envelope_formula N

/-- Theorem 2.3, one-topology caterpillar mass. Source-reviewed, uncompiled proof draft. -/
theorem yule_caterpillar_formula (t : Tree) (ht : Caterpillar t) :
    yule t = (2 : ℝ) ^ forks t /
      ((Nat.factorial (forks t + 1) : ℝ) * (Nat.factorial (forks t) : ℝ)) := by
  exact HaarCorrection.yule_caterpillar_formula t ht

/-- Theorem 2.3, triangular exponent. Source-reviewed, uncompiled proof draft. -/
theorem triangle_identity (N : ℕ) : 2 * triangle N = N * (N + 1) := by
  exact HaarCorrection.triangle_identity N

/-- Theorem 2.3, explicit lower bound. Source-reviewed, uncompiled proof draft. -/
theorem envelope_explicit_lower (N : ℕ) :
    (2 : ℝ) ^ triangle N /
        ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ)) ≤ envelope N := by
  exact HaarCorrection.envelope_explicit_lower N

/-- Theorem 3.1, optimality. Source-reviewed, uncompiled proof draft. -/
theorem rejection_upper (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (x : Ω) (hx : L.P x = M * L.Q x) {a : Ω → ℝ} {c : ℝ}
    (hc : ExactCorrection L a c) : c ≤ 1 / M := by
  exact HaarCorrection.rejection_upper L hM x hx hc

/-- Theorem 3.1, attainment. Source-reviewed, uncompiled proof draft. -/
theorem rejection_attained (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, L.P x ≤ M * L.Q x) :
    ExactCorrection L (optimalAccept L M) (1 / M) := by
  exact HaarCorrection.rejection_attained L hM hb

/-- Theorem 3.1, success probability. Source-reviewed, uncompiled proof draft. -/
theorem correction_success (L : ProbabilityPair Ω) {a : Ω → ℝ} {c : ℝ}
    (hc : ExactCorrection L a c) : (∑ x, L.Q x * a x) = c := by
  exact HaarCorrection.correction_success L hc

/-- Equation (3.2), standard independence-MH acceptance. Source-reviewed, uncompiled proof draft. -/
theorem accepted_standard (L : ProbabilityPair Ω) (x y : Ω) :
    accepted L x y = L.Q y *
      min 1 ((L.P y * L.Q x) / (L.P x * L.Q y)) := by
  exact HaarCorrection.accepted_standard L x y

/-- Proposition 3.2, stochastic kernel. Source-reviewed, uncompiled proof draft. -/
theorem mh_rows (L : ProbabilityPair Ω) (x : Ω) :
    (∀ y, 0 ≤ mhKernel L x y) ∧ (∑ y, mhKernel L x y) = 1 := by
  exact HaarCorrection.mh_rows L x

/-- Proposition 3.2, stationarity. Source-reviewed, uncompiled proof draft. -/
theorem mh_stationary (L : ProbabilityPair Ω) (y : Ω) :
    (∑ x, L.P x * mhKernel L x y) = L.P y := by
  exact HaarCorrection.mh_stationary L y

/-- Proposition 3.2, exact maximizing row. Source-reviewed, uncompiled proof draft. -/
theorem mh_at_max (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ y, L.P y ≤ M * L.Q y) (x : Ω) (hx : L.P x = M * L.Q x) :
    mhKernel L x = mixture L.P x (1 - 1 / M) := by
  exact HaarCorrection.mh_at_max L hM hb x hx

/-- Proposition 3.2, exact law at every time. Source-reviewed, uncompiled proof draft. -/
theorem mh_law_at_max (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ y, L.P y ≤ M * L.Q y) (x : Ω) (hx : L.P x = M * L.Q x)
    (t : ℕ) : lawAfter (mhKernel L) x t = mixture L.P x ((1 - 1 / M) ^ t) := by
  exact HaarCorrection.mh_law_at_max L hM hb x hx t

/-- Theorem 3.3, finite total-variation identity. Source-reviewed, uncompiled proof draft. -/
theorem mixture_tv (L : ProbabilityPair Ω) (x : Ω) {c : ℝ} (hc : 0 ≤ c) :
    totalVariation (mixture L.P x c) L.P = c * (1 - L.P x) := by
  exact HaarCorrection.mixture_tv L x hc

/-- Theorem 3.3, exact total variation. Source-reviewed, uncompiled proof draft. -/
theorem mh_tv_at_max (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ y, L.P y ≤ M * L.Q y) (x : Ω) (hx : L.P x = M * L.Q x)
    (t : ℕ) : totalVariation (lawAfter (mhKernel L) x t) L.P =
      (1 - L.P x) * (1 - 1 / M) ^ t := by
  exact HaarCorrection.mh_tv_at_max L hM hb x hx t

/-- Proposition 3.4, one-state second moment. Source-reviewed, uncompiled proof draft. -/
theorem importance_lower (L : ProbabilityPair Ω) {M : ℝ}
    (x : Ω) (hx : L.P x = M * L.Q x) : L.P x * M ≤ weightSecondMoment L := by
  exact HaarCorrection.importance_lower L x hx

/-- Proposition 3.4, maximizing-set second moment. Source-reviewed, uncompiled proof draft. -/
theorem importance_maxset_lower (L : ProbabilityPair Ω) {M : ℝ} (C : Finset Ω)
    (hC : ∀ x ∈ C, L.P x = M * L.Q x) :
    M * (∑ x ∈ C, L.P x) ≤ weightSecondMoment L := by
  exact HaarCorrection.importance_maxset_lower L C hC

/-- Theorem 2.3, explicit labelled-model interface. Source-reviewed, uncompiled proof draft. -/
theorem model_envelope (L : ProbabilityPair Ω) (N : ℕ) (H : HaarYuleModel L N) :
    (∀ x, L.P x ≤ envelope N * L.Q x) ∧
    (∀ x, L.P x = envelope N * L.Q x ↔ Caterpillar (H.shape x)) := by
  exact HaarCorrection.model_envelope L N H

/-- Theorem 3.1, Haar-to-Yule specialization. Source-reviewed, uncompiled proof draft. -/
theorem model_optimal_rejection (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) :
    ExactCorrection L (optimalAccept L (envelope N)) (1 / envelope N) ∧
    ∀ (a : Ω → ℝ) (c : ℝ), ExactCorrection L a c → c ≤ 1 / envelope N := by
  exact HaarCorrection.model_optimal_rejection L N H

/-- Theorem 3.3, Haar-to-Yule specialization. Source-reviewed, uncompiled proof draft. -/
theorem model_mh_caterpillar (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) (x : Ω) (hx : Caterpillar (H.shape x)) (t : ℕ) :
    totalVariation (lawAfter (mhKernel L) x t) L.P =
      (1 - (2 : ℝ) ^ N /
        ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) *
      (1 - 1 / envelope N) ^ t := by
  exact HaarCorrection.model_mh_caterpillar L N H x hx t

/-- Proposition 3.4, Haar-to-Yule second moment. Source-reviewed, uncompiled proof draft. -/
theorem model_importance_lower (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) :
    ((2 : ℝ) ^ N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) * envelope N ≤
      weightSecondMoment L := by
  exact HaarCorrection.model_importance_lower L N H

/-- Proposition 3.4, explicit growth bound. Source-reviewed, uncompiled proof draft. -/
theorem model_importance_explicit (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) :
    ((2 : ℝ) ^ N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) *
    ((2 : ℝ) ^ triangle N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) ≤
      weightSecondMoment L := by
  exact HaarCorrection.model_importance_explicit L N H

/-- Proposition 3.4, stronger bound under explicit classical labelling count. Source-reviewed, uncompiled proof draft. -/
theorem model_all_caterpillar_importance (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) (C : Finset Ω)
    (hC : ∀ x ∈ C, Caterpillar (H.shape x))
    (hcard : (C.card : ℝ) = (Nat.factorial (N + 1) : ℝ) / 2) :
    ((2 : ℝ) ^ N / (2 * (Nat.factorial N : ℝ))) * envelope N ≤
      weightSecondMoment L := by
  exact HaarCorrection.model_all_caterpillar_importance L N H C hC hcard

end HaarCorrectionChallenge
