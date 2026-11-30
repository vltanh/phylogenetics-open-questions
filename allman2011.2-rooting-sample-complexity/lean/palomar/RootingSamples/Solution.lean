import RootingSamples.ExtensionMain

open scoped BigOperators
open RootingSamples

namespace RootingSamplesChallenge

variable {α β : Type*} [Fintype α] [Fintype β]

theorem cell_bounds {X Y r : ℝ} (h : Valid X Y r) :
    0 ≤ Small X Y r ∧ 0 ≤ Common X Y r ∧ 0 ≤ Major X Y r ∧
    X * Y / 18 ≤ Low X Y r ∧ Low X Y r ≤ High X Y r ∧
    0 ≤ Gap X Y r ∧ Low X Y r + Gap X Y r ≤ X * Y / 6 := by
  exact RootingSamples.cell_bounds h

theorem left_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (leftLaw X Y r) := by
  exact RootingSamples.left_distribution h

theorem right_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (rightLaw X Y r) := by
  exact RootingSamples.right_distribution h

theorem signal_bounds {X Y r : ℝ} (h : Valid X Y r) :
    0 < Signal X Y r ∧ Signal X Y r ≤ 1 := by
  exact RootingSamples.signal_bounds h

theorem gap_signal_identity (X Y r : ℝ) :
    324 * Gap X Y r ^ 2 = X * Y * Signal X Y r := by
  exact RootingSamples.gap_signal_identity X Y r

theorem exact_affinity {X Y r : ℝ} (h : Valid X Y r) :
    Affinity (leftLaw X Y r) (rightLaw X Y r) = 1 - Deficit X Y r := by
  exact RootingSamples.exact_affinity h

theorem deficit_bounds {X Y r : ℝ} (h : Valid X Y r) :
    Signal X Y r / 108 ≤ Deficit X Y r ∧
    Deficit X Y r ≤ Signal X Y r / 24 := by
  exact RootingSamples.deficit_bounds h

theorem affinity_bounds {X Y r : ℝ} (h : Valid X Y r) :
    1 - Signal X Y r / 24 ≤ Affinity (leftLaw X Y r) (rightLaw X Y r) ∧
    Affinity (leftLaw X Y r) (rightLaw X Y r) ≤ 1 - Signal X Y r / 108 := by
  exact RootingSamples.affinity_bounds h

theorem sample_distribution {p : α → ℝ} (hp : Distribution p) (n : ℕ) :
    Distribution (sampleLaw p n) := by
  exact RootingSamples.sample_distribution hp n

theorem sample_affinity {p q : α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∀ n : ℕ, Affinity (sampleLaw p n) (sampleLaw q n) = Affinity p q ^ n := by
  exact RootingSamples.sample_affinity hp hq

theorem sample_all_tests_lower {p q : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) (n : ℕ)
    (t : Sample α n → ℝ) (ht : Test t) :
    Affinity p q ^ (2 * n) / 4 ≤ WorstError (sampleLaw p n) (sampleLaw q n) t := by
  exact RootingSamples.sample_all_tests_lower hp hq n t ht

theorem sample_likelihood_bounds {p q : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) (e : α ≃ α)
    (he : ∀ i, e (e i) = i) (hex : ∀ i, q i = p (e i)) (n : ℕ) :
    Affinity p q ^ (2 * n) / 4 ≤
      WorstError (sampleLaw p n) (sampleLaw q n)
        (likelihoodTest (sampleLaw p n) (sampleLaw q n)) ∧
    WorstError (sampleLaw p n) (sampleLaw q n)
        (likelihoodTest (sampleLaw p n) (sampleLaw q n)) ≤ Affinity p q ^ n / 2 := by
  exact RootingSamples.sample_likelihood_bounds hp hq e he hex n

theorem symmetric_likelihood_minimax {p q : α → ℝ} (e : α ≃ α)
    (he : ∀ i, e (e i) = i) (hq : ∀ i, q i = p (e i)) :
    WorstError p q (likelihoodTest p q) = BayesError p q := by
  exact RootingSamples.symmetric_likelihood_minimax e he hq

theorem root_sample_lower {X Y r : ℝ} (h : Valid X Y r) (m : ℕ)
    (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    (1 - Signal X Y r / 24) ^ (2 * m) / 4 ≤
      WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m) t := by
  exact RootingSamples.root_sample_lower h m t ht

theorem root_sample_upper {X Y r : ℝ} (h : Valid X Y r) (m : ℕ) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  exact RootingSamples.root_sample_upper h m

theorem root_likelihood_minimax {X Y r : ℝ} (h : Valid X Y r) (m : ℕ)
    (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤
      WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m) t := by
  exact RootingSamples.root_likelihood_minimax h m t ht

theorem branch_parameters_valid {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Valid (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z)) := by
  exact RootingSamples.branch_parameters_valid hx hy hz

theorem signal_in_branch_lengths (x y z : ℝ) :
    Signal (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z)) =
      Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 := by
  exact RootingSamples.signal_in_branch_lengths x y z

theorem positive_branch_lower {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (m : ℕ) (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    (1 - Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 / 24) ^ (2 * m) / 4 ≤
    WorstError
      (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m) t := by
  exact RootingSamples.positive_branch_lower hx hy hz m t ht

theorem positive_branch_upper {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (m : ℕ) :
    WorstError
      (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (likelihoodTest
        (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
        (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)) ≤
    (1 - Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 / 108) ^ m / 2 := by
  exact RootingSamples.positive_branch_upper hx hy hz m

theorem negative_log_bounds {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u / (1 - u) := by
  exact RootingSamples.negative_log_bounds hu hu1

theorem necessary_sample_count {X Y r η : ℝ} (h : Valid X Y r) (hη : 0 < η)
    (m : ℕ) (t : Sample (Fin 15) m → ℝ) (ht : Test t)
    (herr : WorstError (sampleLaw (leftLaw X Y r) m)
      (sampleLaw (rightLaw X Y r) m) t ≤ η) :
    Real.log (1 / (4 * η)) / (-2 * Real.log (1 - Signal X Y r / 24)) ≤ (m : ℝ) := by
  exact RootingSamples.necessary_sample_count h hη m t ht herr

theorem sufficient_sample_count {X Y r η : ℝ} (h : Valid X Y r) (hη : 0 < η)
    (m : ℕ)
    (hm : Real.log (1 / (2 * η)) / (-Real.log (1 - Signal X Y r / 108)) ≤ (m : ℝ)) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤ η := by
  exact RootingSamples.sufficient_sample_count h hη m hm

theorem channel_distribution {p : α → ℝ} {K : α → β → ℝ}
    (hp : Distribution p) (hK : Channel K) : Distribution (channelLaw p K) := by
  exact RootingSamples.channel_distribution hp hK

theorem contaminated_distribution {u v : β → ℝ} {q : ℝ}
    (hu : Distribution u) (hv : Distribution v) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    Distribution (contaminated q u v) := by
  exact RootingSamples.contaminated_distribution hu hv hq hq1

theorem channel_affinity {p q : α → ℝ} {K : α → β → ℝ}
    (hp : Distribution p) (hq : Distribution q) (hK : Channel K) :
    Affinity p q ≤ Affinity (channelLaw p K) (channelLaw q K) := by
  exact RootingSamples.channel_affinity hp hq hK

theorem contaminated_channel_affinity {p q : α → ℝ} {K : α → β → ℝ}
    {b₀ b₁ : β → ℝ} {δ : ℝ}
    (hp : Distribution p) (hq : Distribution q) (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) * Affinity p q ≤
      Affinity (contaminated δ (channelLaw p K) b₀)
        (contaminated δ (channelLaw q K) b₁) := by
  exact RootingSamples.contaminated_channel_affinity hp hq hK hb₀ hb₁ hδ hδ1

theorem channel_sample_lower {p q : α → ℝ} {K : α → β → ℝ}
    {b₀ b₁ : β → ℝ} {δ : ℝ}
    (hp : Distribution p) (hq : Distribution q) (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    ((1 - δ) * Affinity p q) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw p K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw q K) b₁) m) test := by
  exact RootingSamples.channel_sample_lower hp hq hK hb₀ hb₁ hδ hδ1 m test htest

theorem marginal_expectation (π : β → α) (u : β → ℝ) (f : α → ℝ) :
    (∑ b, u b * f (π b)) = ∑ a, marginal π u a * f a := by
  exact RootingSamples.marginal_expectation π u f

theorem sample_marginal_expectation (π : β → α) {u : β → ℝ} {p : α → ℝ}
    (hπ : ∀ a, marginal π u a = p a) :
    ∀ (m : ℕ) (f : Sample α m → ℝ),
      (∑ w, sampleLaw u m w * f (sampleMap π m w)) =
        ∑ v, sampleLaw p m v * f v := by
  exact RootingSamples.sample_marginal_expectation π hπ

theorem sample_risk_lift (π : β → α) {u v : β → ℝ} {p q : α → ℝ}
    (hπp : ∀ a, marginal π u a = p a) (hπq : ∀ a, marginal π v a = q a)
    (m : ℕ) (test : Sample α m → ℝ) :
    WorstError (sampleLaw u m) (sampleLaw v m) (fun w => test (sampleMap π m w)) =
      WorstError (sampleLaw p m) (sampleLaw q m) test := by
  exact RootingSamples.sample_risk_lift π hπp hπq m test

theorem expanded_root_lower {X Y r δ : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    ((1 - δ) * (1 - Signal X Y r / 24)) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test := by
  exact RootingSamples.expanded_root_lower h hK hb₀ hb₁ hδ hδ1 m test htest

theorem expanded_budget_lower {X Y r δ : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁)
    (hδ : 0 ≤ δ) (hbudget : δ ≤ Signal X Y r / 24)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    (1 - Signal X Y r / 12) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test := by
  exact RootingSamples.expanded_budget_lower h hK hb₀ hb₁ hδ hbudget m test htest

theorem expanded_restriction_upper {X Y r : ℝ} (h : Valid X Y r)
    (π : β → Fin 15) {u v : β → ℝ}
    (hπp : ∀ a, marginal π u a = leftLaw X Y r a)
    (hπq : ∀ a, marginal π v a = rightLaw X Y r a) (m : ℕ) :
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => likelihoodTest (sampleLaw (leftLaw X Y r) m)
        (sampleLaw (rightLaw X Y r) m) (sampleMap π m w)) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  exact RootingSamples.expanded_restriction_upper h π hπp hπq m

theorem collapseCoeff_bounds (n : ℕ) : 1 ≤ CollapseCoeff n ∧ CollapseCoeff n < 3 := by
  exact RootingSamples.collapseCoeff_bounds n

theorem collapseCoeff_mono {n m : ℕ} (hnm : n ≤ m) :
    CollapseCoeff n ≤ CollapseCoeff m := by
  exact RootingSamples.collapseCoeff_mono hnm

theorem collapseCoeff_rec (n : ℕ) :
    (CollapseRate n - 1) * CollapseCoeff (n + 1) = CollapseRate n * CollapseCoeff n := by
  exact RootingSamples.collapseCoeff_rec n

theorem collapseCoeff_product (n : ℕ) :
    (∏ i ∈ Finset.range n, CollapseRate i / (CollapseRate i - 1)) = CollapseCoeff n := by
  exact RootingSamples.collapseCoeff_product n

theorem exponential_convolution (rate a b t : ℝ)
    (hcoeff : (rate - 1) * b = rate * a) :
    Real.exp (-(rate * t)) +
      (∫ s in 0..t, rate * Real.exp (-(rate * s)) * (a * Real.exp (-(t - s)))) =
      b * Real.exp (-t) + (1 - b) * Real.exp (-(rate * t)) := by
  exact RootingSamples.exponential_convolution rate a b t hcoeff

theorem collapse_tail_bound {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    f n t ≤ CollapseCoeff n * Real.exp (-t) := by
  exact RootingSamples.collapse_tail_bound h n t ht

theorem collapse_tail_uniform {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : f n t ≤ 3 * Real.exp (-t) := by
  exact RootingSamples.collapse_tail_uniform h n t ht

theorem entering_tail_bound {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    {k maximum : ℕ} (hk : k ≤ maximum) (t : ℝ) (ht : 0 ≤ t) :
    enteringTail f k t ≤ CollapseCoeff (maximum - 2) * Real.exp (-t) := by
  exact RootingSamples.entering_tail_bound h hk t ht

theorem mixed_collapse_tail {α : Type*} [Fintype α] {f : ℕ → ℝ → ℝ}
    (h : CollapseRecurrence f) (weights : α → ℝ) (hw : Distribution weights)
    (count : α → ℕ) (maximum : ℕ) (hcount : ∀ a, count a ≤ maximum)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ a, weights a * enteringTail f (count a) t) ≤
      CollapseCoeff (maximum - 2) * Real.exp (-t) := by
  exact RootingSamples.mixed_collapse_tail h weights hw count maximum hcount t ht

theorem mixed_collapse_tail_uniform {α : Type*} [Fintype α] {f : ℕ → ℝ → ℝ}
    (h : CollapseRecurrence f) (weights : α → ℝ) (hw : Distribution weights)
    (count : α → ℕ) (maximum : ℕ) (hcount : ∀ a, count a ≤ maximum)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ a, weights a * enteringTail f (count a) t) ≤ 3 * Real.exp (-t) := by
  exact RootingSamples.mixed_collapse_tail_uniform h weights hw count maximum hcount t ht

theorem isolation_stem_budget {ε t q : ℝ} (hε : 0 < ε)
    (ht : Real.log (72 / ε) ≤ t) (hq : q ≤ 3 * Real.exp (-t)) : q ≤ ε / 24 := by
  exact RootingSamples.isolation_stem_budget hε ht hq

theorem ternary_log_ratio {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ (m : ℕ) (w : Sample (Fin 3) m),
      Real.log (sampleLaw (ternaryLaw a b c) m w) -
        Real.log (sampleLaw (ternaryLaw b a c) m w) =
      netScore m w * (Real.log a - Real.log b) := by
  exact RootingSamples.ternary_log_ratio ha hb hc

theorem ternary_likelihood_sign {a b c : ℝ} (hb : 0 < b) (hab : b < a) (hc : 0 < c)
    (m : ℕ) (w : Sample (Fin 3) m) :
    likelihoodTest (sampleLaw (ternaryLaw a b c) m)
      (sampleLaw (ternaryLaw b a c) m) w = signTest m w := by
  exact RootingSamples.ternary_likelihood_sign hb hab hc m w

theorem sign_is_test (m : ℕ) : Test (signTest m) := by
  exact RootingSamples.sign_is_test m

theorem signed_cells {X Y r : ℝ} (h : Valid X Y r) :
    0 < 2 * Low X Y r ∧
      2 * Low X Y r < 2 * (Low X Y r + Gap X Y r) ∧
      0 < 1 - 4 * Low X Y r - 2 * Gap X Y r := by
  exact RootingSamples.signed_cells h

theorem signed_left_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (signedLeft X Y r) := by
  exact RootingSamples.signed_left_distribution h

theorem signed_right_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (signedRight X Y r) := by
  exact RootingSamples.signed_right_distribution h

theorem sign_marginal_left (X Y r : ℝ) (a : Fin 3) :
    marginal signProjection (leftLaw X Y r) a = signedLeft X Y r a := by
  exact RootingSamples.sign_marginal_left X Y r a

theorem sign_marginal_right (X Y r : ℝ) (a : Fin 3) :
    marginal signProjection (rightLaw X Y r) a = signedRight X Y r a := by
  exact RootingSamples.sign_marginal_right X Y r a

theorem signed_exact_affinity {X Y r : ℝ} (h : Valid X Y r) :
    Affinity (signedLeft X Y r) (signedRight X Y r) =
      1 - 2 * (Real.sqrt (Low X Y r + Gap X Y r) - Real.sqrt (Low X Y r)) ^ 2 := by
  exact RootingSamples.signed_exact_affinity h

theorem signed_affinity_upper {X Y r : ℝ} (h : Valid X Y r) :
    Affinity (signedLeft X Y r) (signedRight X Y r) ≤ 1 - Signal X Y r / 108 := by
  exact RootingSamples.signed_affinity_upper h

theorem signed_sample_upper {X Y r : ℝ} (h : Valid X Y r) (m : ℕ) :
    WorstError (sampleLaw (signedLeft X Y r) m) (sampleLaw (signedRight X Y r) m)
      (signTest m) ≤ (1 - Signal X Y r / 108) ^ m / 2 := by
  exact RootingSamples.signed_sample_upper h m

theorem parameter_free_root_upper {X Y r : ℝ} (h : Valid X Y r) (m : ℕ) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (fun w => signTest m (sampleMap signProjection m w)) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  exact RootingSamples.parameter_free_root_upper h m

theorem parameter_free_expanded_upper {X Y r : ℝ} (h : Valid X Y r)
    (π : β → Fin 15) {u v : β → ℝ}
    (hπp : ∀ a, marginal π u a = leftLaw X Y r a)
    (hπq : ∀ a, marginal π v a = rightLaw X Y r a) (m : ℕ) :
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => signTest m (sampleMap signProjection m (sampleMap π m w))) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  exact RootingSamples.parameter_free_expanded_upper h π hπp hπq m

theorem parameter_free_unknown_upper {X₀ Y₀ r₀ X₁ Y₁ r₁ ε : ℝ}
    (h₀ : Valid X₀ Y₀ r₀) (h₁ : Valid X₁ Y₁ r₁)
    (hε₀ : ε ≤ Signal X₀ Y₀ r₀) (hε₁ : ε ≤ Signal X₁ Y₁ r₁)
    (π : β → Fin 15) {u v : β → ℝ}
    (hπp : ∀ a, marginal π u a = leftLaw X₀ Y₀ r₀ a)
    (hπq : ∀ a, marginal π v a = rightLaw X₁ Y₁ r₁ a) (m : ℕ) :
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => signTest m (sampleMap signProjection m (sampleMap π m w))) ≤
      (1 - ε / 108) ^ m / 2 := by
  exact RootingSamples.parameter_free_unknown_upper h₀ h₁ hε₀ hε₁ π hπp hπq m

theorem isolated_clade_lower {X Y r δ stem : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ)
    (hcollapse : δ ≤ 3 * Real.exp (-stem))
    (hstem : Real.log (72 / Signal X Y r) ≤ stem)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    (1 - Signal X Y r / 12) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test := by
  exact RootingSamples.isolated_clade_lower h hK hb₀ hb₁ hδ hcollapse hstem m test htest

theorem isolated_expansion_bounds {X Y r δ stem : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ u v : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ)
    (hcollapse : δ ≤ 3 * Real.exp (-stem))
    (hstem : Real.log (72 / Signal X Y r) ≤ stem)
    (hu : u = contaminated δ (channelLaw (leftLaw X Y r) K) b₀)
    (hv : v = contaminated δ (channelLaw (rightLaw X Y r) K) b₁)
    (π : β → Fin 15)
    (hπp : ∀ a, marginal π u a = leftLaw X Y r a)
    (hπq : ∀ a, marginal π v a = rightLaw X Y r a)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    (1 - Signal X Y r / 12) ^ (2 * m) / 4 ≤
        WorstError (sampleLaw u m) (sampleLaw v m) test ∧
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => signTest m (sampleMap signProjection m (sampleMap π m w))) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  exact RootingSamples.isolated_expansion_bounds h hK hb₀ hb₁ hδ hcollapse hstem hu hv π hπp hπq m test htest

theorem expanded_necessary_sample_count {X Y r δ stem η : ℝ}
    (h : Valid X Y r) (hη : 0 < η)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ)
    (hcollapse : δ ≤ 3 * Real.exp (-stem))
    (hstem : Real.log (72 / Signal X Y r) ≤ stem)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test)
    (herr : WorstError
      (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
      (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test ≤ η) :
    Real.log (1 / (4 * η)) / (-2 * Real.log (1 - Signal X Y r / 12)) ≤ (m : ℝ) := by
  exact RootingSamples.expanded_necessary_sample_count h hη hK hb₀ hb₁ hδ hcollapse hstem m test htest herr

end RootingSamplesChallenge
