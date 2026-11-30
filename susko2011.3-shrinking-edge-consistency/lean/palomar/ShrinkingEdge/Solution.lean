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
end
end ShrinkingEdgeChallenge
