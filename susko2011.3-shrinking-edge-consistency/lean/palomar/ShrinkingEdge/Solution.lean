import ShrinkingEdge.Main

namespace ShrinkingEdgeChallenge
open ShrinkingEdge Filter
open scoped BigOperators
noncomputable section

theorem likelihood_support {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 ≤ q a)
    (hfit : likelihood c p ≤ likelihood c q) (a : α) (hc : 0 < c a) :
    0 < q a := by
  apply ShrinkingEdge.likelihood_support <;> assumption

theorem likelihood_log_score {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 ≤ q a)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    0 ≤ ∑ a, empirical c a * Real.log (q a / p a) := by
  apply ShrinkingEdge.likelihood_log_score <;> assumption

theorem likelihood_affinity {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 ≤ q a)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    1 ≤ ∑ a, empirical c a * rootRatio p q a := by
  apply ShrinkingEdge.likelihood_affinity <;> assumption

theorem likelihood_hellinger_bound {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (hq : IsLaw q)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    hellingerSq p q ≤ 4 * pearson p (empirical c) := by
  apply ShrinkingEdge.likelihood_hellinger_bound <;> assumption

theorem likelihood_l1_bound {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (hq : IsLaw q)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    l1 p q ^ 2 ≤ 16 * pearson p (empirical c) := by
  apply ShrinkingEdge.likelihood_l1_bound <;> assumption

theorem expected_count {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (n : ℕ) (a : α) :
    expect p n (fun w => (counts w a : ℝ)) = n * p a := by
  apply ShrinkingEdge.expected_count <;> assumption

theorem expected_count_square {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (n : ℕ) (a : α) :
    expect p n (fun w => (counts w a : ℝ) ^ 2) =
      n * p a + (n : ℝ) * (n - 1 : ℝ) * p a ^ 2 := by
  apply ShrinkingEdge.expected_count_square <;> assumption

theorem expected_pearson {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (n : ℕ) (hn : 0 < n) :
    expect p n (fun w => pearson p (empirical (counts w))) =
      ((Fintype.card α : ℝ) - 1) / n := by
  apply ShrinkingEdge.expected_pearson <;> assumption

theorem bad_fit_risk {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a)
    (wrong : (α → ℝ) → Prop) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hwrong : ∀ q, wrong q → IsLaw q ∧ δ ≤ L * l1 p q)
    (n : ℕ) (hn : 0 < n) :
    probability p n (badFit p wrong) ≤
      16 * L ^ 2 * ((Fintype.card α : ℝ) - 1) / ((n : ℝ) * δ ^ 2) := by
  apply ShrinkingEdge.bad_fit_risk <;> assumption

theorem kernel_comp (r : ℕ) (hr : 0 < r) (a b : ℝ) (i k : Fin r) :
    (∑ j, kernel r a i j * kernel r b j k) = kernel r (a * b) i k := by
  apply ShrinkingEdge.kernel_comp <;> assumption

theorem quartetLaw_isLaw (r : ℕ) (hr : 0 < r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) : IsLaw (quartetLaw r a b y c d) := by
  apply ShrinkingEdge.quartetLaw_isLaw <;> assumption

theorem quartetLaw_pos (r : ℕ) (hr : 0 < r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (ha : a < 1) (hb : b < 1)
    (hc : c < 1) (hd : d < 1) (x : Pattern r) : 0 < quartetLaw r a b y c d x := by
  apply ShrinkingEdge.quartetLaw_pos <;> assumption

theorem quartet_correlations (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    corr r (quartetLaw r a b y c d) 0 1 = a*b ∧
    corr r (quartetLaw r a b y c d) 0 2 = y*(a*c) ∧
    corr r (quartetLaw r a b y c d) 0 3 = y*(a*d) ∧
    corr r (quartetLaw r a b y c d) 1 2 = y*(b*c) ∧
    corr r (quartetLaw r a b y c d) 1 3 = y*(b*d) ∧
    corr r (quartetLaw r a b y c d) 2 3 = c*d := by
  apply ShrinkingEdge.quartet_correlations <;> assumption

theorem gap2_true (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap2 r (quartetLaw r a b y c d) = a*b*c*d*(1-y^2) := by
  apply ShrinkingEdge.gap2_true <;> assumption

theorem gap3_true (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap3 r (quartetLaw r a b y c d) = a*b*c*d*(1-y^2) := by
  apply ShrinkingEdge.gap3_true <;> assumption

theorem gap2_wrong (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap2 r (topologyLaw r 1 a b y c d) = 0 := by
  apply ShrinkingEdge.gap2_wrong <;> assumption

theorem gap3_wrong (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap3 r (topologyLaw r 2 a b y c d) = 0 := by
  apply ShrinkingEdge.gap3_wrong <;> assumption

theorem corr_abs_le_one (r : ℕ) (hr : 2 ≤ r) (p : Pattern r → ℝ)
    (hp : IsLaw p) (i j : Fin 4) : |corr r p i j| ≤ 1 := by
  apply ShrinkingEdge.corr_abs_le_one <;> assumption

theorem corr_lipschitz (r : ℕ) (hr : 2 ≤ r) (p q : Pattern r → ℝ)
    (i j : Fin 4) :
    |corr r p i j - corr r q i j| ≤ ((r : ℝ) / (r - 1)) * l1 p q := by
  apply ShrinkingEdge.corr_lipschitz <;> assumption

theorem gap2_lipschitz (r : ℕ) (hr : 2 ≤ r) (p q : Pattern r → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    |gap2 r p - gap2 r q| ≤ (4 * (r : ℝ) / (r - 1)) * l1 p q := by
  apply ShrinkingEdge.gap2_lipschitz <;> assumption

theorem gap3_lipschitz (r : ℕ) (hr : 2 ≤ r) (p q : Pattern r → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    |gap3 r p - gap3 r q| ≤ (4 * (r : ℝ) / (r - 1)) * l1 p q := by
  apply ShrinkingEdge.gap3_lipschitz <;> assumption

theorem wrong_quartet_separation (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (hδ : 0 < a*b*c*d*(1-y^2))
    (q : Pattern r → ℝ) (hw : wrongQuartet r q) :
    IsLaw q ∧ a*b*c*d*(1-y^2) ≤ (4 * (r : ℝ) / (r - 1)) *
      l1 (quartetLaw r a b y c d) q := by
  apply ShrinkingEdge.wrong_quartet_separation <;> assumption

theorem ml_quartet_exists (r : ℕ) (c₀ : Pattern r → ℕ) :
    ∃ f : QuartetFit, IsMLQuartet r c₀ f := by
  apply ShrinkingEdge.ml_quartet_exists <;> assumption

theorem quartet_risk_bound (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (ha : a < 1) (hb : b < 1)
    (hc : c < 1) (hd : d < 1) (hδ : 0 < a*b*c*d*(1-y^2))
    (n : ℕ) (hn : 0 < n) :
    quartetRisk r a b y c d n ≤
      256 * ((r : ℝ) / (r - 1)) ^ 2 * ((r : ℝ) ^ 4 - 1) /
      ((n : ℝ) * (a*b*c*d*(1-y^2)) ^ 2) := by
  apply ShrinkingEdge.quartet_risk_bound <;> assumption

theorem wrong_maximum_implies_bad (r : ℕ) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (n : ℕ) (w : Sample (Pattern r) n)
    (f : QuartetFit) (hf : IsMLQuartet r (counts w) f) (ht : f.topology ≠ 0) :
    badFit (quartetLaw r a b y c d) (wrongQuartet r) w := by
  apply ShrinkingEdge.wrong_maximum_implies_bad <;> assumption

theorem ml_wrong_probability_le_risk (r : ℕ) (hr : 0 < r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (n : ℕ) (est : Sample (Pattern r) n → QuartetFit)
    (hest : ∀ w, IsMLQuartet r (counts w) (est w)) :
    probability (quartetLaw r a b y c d) n (fun w => (est w).topology ≠ 0) ≤
      quartetRisk r a b y c d n := by
  apply ShrinkingEdge.ml_wrong_probability_le_risk <;> assumption

theorem ml_topology_risk_bound (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (ha : a < 1) (hb : b < 1)
    (hc : c < 1) (hd : d < 1) (hδ : 0 < a*b*c*d*(1-y^2))
    (n : ℕ) (hn : 0 < n) (est : Sample (Pattern r) n → QuartetFit)
    (hest : ∀ w, IsMLQuartet r (counts w) (est w)) :
    probability (quartetLaw r a b y c d) n (fun w => (est w).topology ≠ 0) ≤
      256 * ((r : ℝ) / (r - 1)) ^ 2 * ((r : ℝ) ^ 4 - 1) /
      ((n : ℝ) * (a*b*c*d*(1-y^2)) ^ 2) := by
  apply ShrinkingEdge.ml_topology_risk_bound <;> assumption

theorem shrinking_signal_consistency (r : ℕ) (hr : 2 ≤ r)
    (a b y c d : ℕ → ℝ) (h : ∀ n, ValidEdges (a n) (b n) (y n) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (hδ : ∀ n, 0 < a n*b n*c n*d n*(1-y n^2))
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) *
      (a n*b n*c n*d n*(1-y n^2)) ^ 2) atTop atTop) :
    Tendsto (fun n => quartetRisk r (a n) (b n) (y n) (c n) (d n) n) atTop (𝓝 0) := by
  apply ShrinkingEdge.shrinking_signal_consistency <;> assumption

theorem root_n_edge_consistency (r : ℕ) (hr : 2 ≤ r)
    (a b y c d : ℕ → ℝ) (h : ∀ n, ValidEdges (a n) (b n) (y n) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (hy : ∀ n, y n < 1) (A : ℝ) (hA : 0 < A)
    (hprod : ∀ n, A ≤ a n*b n*c n*d n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (1-y n)^2) atTop atTop) :
    Tendsto (fun n => quartetRisk r (a n) (b n) (y n) (c n) (d n) n) atTop (𝓝 0) := by
  apply ShrinkingEdge.root_n_edge_consistency <;> assumption

theorem exp_edge_comparison (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t := by
  apply ShrinkingEdge.exp_edge_comparison <;> assumption

theorem length_scale_to_fidelity (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hsmall : ∀ᶠ n in atTop, t n ≤ 1)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * t n ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - Real.exp (-t n)) ^ 2) atTop atTop := by
  apply ShrinkingEdge.length_scale_to_fidelity <;> assumption

theorem ml_success_tends_one (r : ℕ) (hr : 2 ≤ r)
    (a b y c d : ℕ → ℝ) (h : ∀ n, ValidEdges (a n) (b n) (y n) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (hy : ∀ n, y n < 1) (A : ℝ) (hA : 0 < A)
    (hprod : ∀ n, A ≤ a n*b n*c n*d n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (1-y n)^2) atTop atTop)
    (est : (n : ℕ) → Sample (Pattern r) n → QuartetFit)
    (hest : ∀ n w, IsMLQuartet r (counts w) (est n w)) :
    Tendsto (fun n => probability (quartetLaw r (a n) (b n) (y n) (c n) (d n)) n
      (fun w => (est n w).topology = 0)) atTop (𝓝 1) := by
  apply ShrinkingEdge.ml_success_tends_one <;> assumption

theorem shrinking_length_ml_consistency (r : ℕ) (hr : 2 ≤ r)
    (a b t c d : ℕ → ℝ)
    (h : ∀ n, ValidEdges (a n) (b n) (Real.exp (-t n)) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (A : ℝ) (hA : 0 < A) (hprod : ∀ n, A ≤ a n*b n*c n*d n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * t n ^ 2) atTop atTop)
    (est : (n : ℕ) → Sample (Pattern r) n → QuartetFit)
    (hest : ∀ n w, IsMLQuartet r (counts w) (est n w)) :
    Tendsto (fun n => probability
      (quartetLaw r (a n) (b n) (Real.exp (-t n)) (c n) (d n)) n
      (fun w => (est n w).topology = 0)) atTop (𝓝 1) := by
  apply ShrinkingEdge.shrinking_length_ml_consistency <;> assumption

theorem gmLaw_isLaw (r : ℕ) (H A B C D : StateMatrix r)
    (h : ValidGM r H A B C D) : IsLaw (gmLaw r H A B C D) := by
  apply ShrinkingEdge.gmLaw_isLaw <;> assumption

theorem gmLaw_pos (r : ℕ) (H A B C D : StateMatrix r)
    (h : ValidGM r H A B C D)
    (hA : ∀ u v, 0 < A u v) (hB : ∀ u v, 0 < B u v)
    (hC : ∀ u v, 0 < C u v) (hD : ∀ u v, 0 < D u v)
    (x : Pattern r) : 0 < gmLaw r H A B C D x := by
  apply ShrinkingEdge.gmLaw_pos <;> assumption

theorem gm_pair_matrices (r : ℕ) (H A B C D : StateMatrix r)
    (hA : IsKernel r A) (hB : IsKernel r B)
    (hC : IsKernel r C) (hD : IsKernel r D) :
    pairJoint r (gmLaw r H A B C D) 0 1 =
      A.transpose * Matrix.diagonal (rowMarginal r H) * B ∧
    pairJoint r (gmLaw r H A B C D) 0 2 = A.transpose * H * C ∧
    pairJoint r (gmLaw r H A B C D) 0 3 = A.transpose * H * D ∧
    pairJoint r (gmLaw r H A B C D) 1 2 = B.transpose * H * C ∧
    pairJoint r (gmLaw r H A B C D) 1 3 = B.transpose * H * D ∧
    pairJoint r (gmLaw r H A B C D) 2 3 =
      C.transpose * Matrix.diagonal (colMarginal r H) * D := by
  apply ShrinkingEdge.gm_pair_matrices <;> assumption

theorem gm_pair_determinants (r : ℕ) (H A B C D : StateMatrix r)
    (hA : IsKernel r A) (hB : IsKernel r B)
    (hC : IsKernel r C) (hD : IsKernel r D) :
    detPair r (gmLaw r H A B C D) 0 1 = A.det * (∏ u, rowMarginal r H u) * B.det ∧
    detPair r (gmLaw r H A B C D) 0 2 = A.det * H.det * C.det ∧
    detPair r (gmLaw r H A B C D) 0 3 = A.det * H.det * D.det ∧
    detPair r (gmLaw r H A B C D) 1 2 = B.det * H.det * C.det ∧
    detPair r (gmLaw r H A B C D) 1 3 = B.det * H.det * D.det ∧
    detPair r (gmLaw r H A B C D) 2 3 = C.det * (∏ v, colMarginal r H v) * D.det := by
  apply ShrinkingEdge.gm_pair_determinants <;> assumption

theorem gm_true_gaps (r : ℕ) (H A B C D : StateMatrix r)
    (hA : IsKernel r A) (hB : IsKernel r B)
    (hC : IsKernel r C) (hD : IsKernel r D) :
    detGap2 r (gmLaw r H A B C D) = determinantSignal r H A B C D ∧
    detGap3 r (gmLaw r H A B C D) = determinantSignal r H A B C D := by
  apply ShrinkingEdge.gm_true_gaps <;> assumption

theorem gm_wrong_gaps (r : ℕ) (H A B C D : StateMatrix r)
    (hA : IsKernel r A) (hB : IsKernel r B)
    (hC : IsKernel r C) (hD : IsKernel r D) :
    detGap2 r (gmTopologyLaw r 1 H A B C D) = 0 ∧
    detGap3 r (gmTopologyLaw r 2 H A B C D) = 0 := by
  apply ShrinkingEdge.gm_wrong_gaps <;> assumption

theorem stationary_determinant_signal (r : ℕ) (π : Fin r → ℝ)
    (Y A B C D : StateMatrix r) (hY : IsKernel r Y)
    (hstationary : ∀ v, (∑ u, π u * Y u v) = π v) :
    determinantSignal r (Matrix.diagonal π * Y) A B C D =
      (∏ u, π u)^2 * A.det * B.det * C.det * D.det * (1 - Y.det^2) := by
  apply ShrinkingEdge.stationary_determinant_signal <;> assumption

theorem determinant_lipschitz (r : ℕ) (A B : StateMatrix r) (ε : ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (hB : ∀ i j, |B i j| ≤ 1)
    (hAB : ∀ i j, |A i j - B i j| ≤ ε) :
    |A.det - B.det| ≤ (r.factorial : ℝ) * r * ε := by
  apply ShrinkingEdge.determinant_lipschitz <;> assumption

theorem detPair_bound (r : ℕ) (p : Pattern r → ℝ) (hp : IsLaw p) (i j : Fin 4) :
    |detPair r p i j| ≤ (r.factorial : ℝ) := by
  apply ShrinkingEdge.detPair_bound <;> assumption

theorem detPair_lipschitz (r : ℕ) (p q : Pattern r → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) (i j : Fin 4) :
    |detPair r p i j - detPair r q i j| ≤
      (r.factorial : ℝ) * r * l1 p q := by
  apply ShrinkingEdge.detPair_lipschitz <;> assumption

theorem determinant_gap_lipschitz (r : ℕ) (p q : Pattern r → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    |detGap2 r p - detGap2 r q| ≤ 4 * r * (r.factorial : ℝ)^2 * l1 p q ∧
    |detGap3 r p - detGap3 r q| ≤ 4 * r * (r.factorial : ℝ)^2 * l1 p q := by
  apply ShrinkingEdge.determinant_gap_lipschitz <;> assumption

theorem wrong_gm_separation (r : ℕ) (H A B C D : StateMatrix r)
    (h : ValidGM r H A B C D) (hδ : 0 < |determinantSignal r H A B C D|)
    (q : Pattern r → ℝ) (hw : wrongGM r q) :
    IsLaw q ∧ |determinantSignal r H A B C D| ≤
      (4 * r * (r.factorial : ℝ)^2) * l1 (gmLaw r H A B C D) q := by
  apply ShrinkingEdge.wrong_gm_separation <;> assumption

theorem general_markov_quartet_risk (r : ℕ) (H A B C D : StateMatrix r)
    (h : ValidGM r H A B C D) (hp0 : ∀ x, 0 < gmLaw r H A B C D x)
    (hδ : 0 < |determinantSignal r H A B C D|) (n : ℕ) (hn : 0 < n) :
    gmRisk r H A B C D n ≤
      256 * (r : ℝ)^2 * (r.factorial : ℝ)^4 * ((r : ℝ)^4 - 1) /
        ((n : ℝ) * determinantSignal r H A B C D ^ 2) := by
  apply ShrinkingEdge.general_markov_quartet_risk <;> assumption

theorem general_markov_signal_consistency (r : ℕ)
    (H A B C D : ℕ → StateMatrix r)
    (h : ∀ n, ValidGM r (H n) (A n) (B n) (C n) (D n))
    (hp0 : ∀ n x, 0 < gmLaw r (H n) (A n) (B n) (C n) (D n) x)
    (hδ : ∀ n, 0 < |determinantSignal r (H n) (A n) (B n) (C n) (D n)|)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) *
      determinantSignal r (H n) (A n) (B n) (C n) (D n) ^ 2) atTop atTop) :
    Tendsto (fun n => gmRisk r (H n) (A n) (B n) (C n) (D n) n) atTop (𝓝 0) := by
  apply ShrinkingEdge.general_markov_signal_consistency <;> assumption

theorem stationary_shrinking_gm_consistency (r : ℕ) (π : Fin r → ℝ)
    (Y A B C D : ℕ → StateMatrix r) (t : ℕ → ℝ)
    (h : ∀ n, ValidGM r (Matrix.diagonal π * Y n) (A n) (B n) (C n) (D n))
    (hp0 : ∀ n x, 0 < gmLaw r (Matrix.diagonal π * Y n) (A n) (B n) (C n) (D n) x)
    (hY : ∀ n, IsKernel r (Y n))
    (hstationary : ∀ n v, (∑ u, π u * Y n u v) = π v)
    (hdet : ∀ n, (Y n).det = Real.exp (-t n))
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a)
    (hprod : ∀ n, a ≤ (∏ u, π u)^2 * (A n).det * (B n).det * (C n).det * (D n).det)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * t n^2) atTop atTop) :
    Tendsto (fun n => gmRisk r (Matrix.diagonal π * Y n)
      (A n) (B n) (C n) (D n) n) atTop (𝓝 0) := by
  apply ShrinkingEdge.stationary_shrinking_gm_consistency <;> assumption

theorem quartetMarginal_isLaw {Ω : Type*} [Fintype Ω]
    (r : ℕ) (project : Ω → Pattern r) (p : Ω → ℝ) (hp : IsLaw p) :
    IsLaw (quartetMarginal r project p) := by
  apply ShrinkingEdge.quartetMarginal_isLaw <;> assumption

theorem quartetMarginal_l1 {Ω : Type*} [Fintype Ω]
    (r : ℕ) (project : Ω → Pattern r) (p q : Ω → ℝ) :
    l1 (quartetMarginal r project p) (quartetMarginal r project q) ≤ l1 p q := by
  apply ShrinkingEdge.quartetMarginal_l1 <;> assumption

theorem quartet_witness_risk {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (r : ℕ) (p : Ω → ℝ) (hp : IsLaw p) (hp0 : ∀ z, 0 < p z)
    (wrong : (Ω → ℝ) → Prop) (δ : ℝ) (hδ : 0 < δ)
    (hwitness : ∀ q, wrong q → IsLaw q ∧
      ∃ (project : Ω → Pattern r) (H A B C D : StateMatrix r),
        ValidGM r H A B C D ∧ quartetMarginal r project p = gmLaw r H A B C D ∧
        δ ≤ |determinantSignal r H A B C D| ∧ wrongGM r (quartetMarginal r project q))
    (n : ℕ) (hn : 0 < n) :
    probability p n (badFit p wrong) ≤
      256 * (r : ℝ)^2 * (r.factorial : ℝ)^4 * ((Fintype.card Ω : ℝ) - 1) /
        ((n : ℝ) * δ^2) := by
  apply ShrinkingEdge.quartet_witness_risk <;> assumption

theorem quartet_witness_consistency {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (r : ℕ) (p : ℕ → Ω → ℝ) (hp : ∀ n, IsLaw (p n))
    (hp0 : ∀ n z, 0 < p n z) (wrong : (Ω → ℝ) → Prop)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hwitness : ∀ n q, wrong q → IsLaw q ∧
      ∃ (project : Ω → Pattern r) (H A B C D : StateMatrix r),
        ValidGM r H A B C D ∧ quartetMarginal r project (p n) = gmLaw r H A B C D ∧
        δ n ≤ |determinantSignal r H A B C D| ∧ wrongGM r (quartetMarginal r project q))
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * δ n^2) atTop atTop) :
    Tendsto (fun n => probability (p n) n (badFit (p n) wrong)) atTop (𝓝 0) := by
  apply ShrinkingEdge.quartet_witness_consistency <;> assumption

theorem chosen_wrong_probability_le_badFit {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℝ) (hp : IsLaw p) (wrong : (Ω → ℝ) → Prop) (n : ℕ)
    (fit : Sample Ω n → Ω → ℝ)
    (hfit : ∀ w, likelihood (counts w) p ≤ likelihood (counts w) (fit w)) :
    probability p n (fun w => wrong (fit w)) ≤ probability p n (badFit p wrong) := by
  apply ShrinkingEdge.chosen_wrong_probability_le_badFit <;> assumption
end
end ShrinkingEdgeChallenge
