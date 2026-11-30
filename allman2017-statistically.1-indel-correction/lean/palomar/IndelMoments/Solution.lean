import IndelMoments.Main

namespace IndelMomentsChallenge

noncomputable section

open IndelMoments
open scoped BigOperators

/-- Sections 2, 3 and 6: supporting finite-law/count bridge. -/
theorem walsh_orthogonality {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Finset I) :
    average (fun _ : I => (1 : ℝ) / 2)
      (fun x => character S x * character T x) = if S = T then 1 else 0 := by
  apply IndelMoments.walsh_orthogonality <;> assumption

/-- Sections 2, 3 and 6: supporting finite-law/count bridge. -/
theorem window_cross_moment {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho : ℝ) (S : Finset I) (W : Window I J) :
    letterAverage rho (fun x e z => character S x * windowSignal W x e z) =
      if S = W.original ∧ W.inserted = ∅ then rho ^ S.card else 0 := by
  apply IndelMoments.window_cross_moment <;> assumption

/-- Sections 2, 3 and 6: supporting finite-law/count bridge. -/
theorem conditional_cross_moment {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho : ℝ) (a : A → Finset I) (b : B → Window I J) (weight : B → ℝ) :
    letterAverage rho (fun x e z => sourceSignal a x * targetSignal b weight x e z) =
      ∑ i, ∑ j, weight j *
        (if a i = (b j).original ∧ (b j).inserted = ∅ then rho ^ (a i).card else 0) := by
  apply IndelMoments.conditional_cross_moment <;> assumption

/-- Sections 2, 3 and 6: supporting finite-law/count bridge. -/
theorem count_contrast_eq {A : Type*} [Fintype A] {k : ℕ}
    (words : A → Fin k → Bool) :
    countContrast words = ∑ a, ∏ j, sign (words a j) := by
  apply IndelMoments.count_contrast_eq <;> assumption

/-- Sections 2, 3 and 6: supporting finite-law/count bridge. -/
theorem weighted_count_contrast_eq {A : Type*} [Fintype A] {k : ℕ}
    (weight : A → ℝ) (words : A → Fin k → Bool) :
    weightedCountContrast weight words = ∑ a, weight a * ∏ j, sign (words a j) := by
  apply IndelMoments.weighted_count_contrast_eq <;> assumption

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem one_profile_count_identity {m : ℕ} (d b x e z : Fin m → Bool) :
    oneProfile d b x e z =
      weightedCountContrast (fun s => if slotActive d b s then 1 else 0)
        (oneSlotWord x e z) := by
  apply IndelMoments.one_profile_count_identity <;> assumption

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem two_profile_count_identity {m : ℕ} (d b x e z : Fin m → Bool) :
    twoProfile d b x e z =
      weightedCountContrast (fun st => adjacentWeight d b st.1 st.2)
        (twoSlotWord x e z) := by
  apply IndelMoments.two_profile_count_identity <;> assumption

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem adjacent_originals_iff {n : ℕ} (d b : Fin (n + 1) → Bool) (i : Fin n) :
    Adjacent d b (i.castSucc, true) (i.succ, true) ↔
      d i.castSucc = true ∧ d i.succ = true ∧ b i.succ = false := by
  apply IndelMoments.adjacent_originals_iff <;> assumption

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem conditional_one_moment {m : ℕ} (rho : ℝ) (d b : Fin m → Bool) :
    letterAverage rho (fun x e z =>
      sourceSignal (fun i : Fin m => {i}) x * oneProfile d b x e z) =
      rho * ∑ i, if d i then 1 else 0 := by
  apply IndelMoments.conditional_one_moment <;> assumption

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem conditional_two_moment {n : ℕ} (rho : ℝ)
    (d b : Fin (n + 1) → Bool) :
    letterAverage rho (fun x e z =>
      sourceSignal originalPairs x * twoProfile d b x e z) =
      rho ^ 2 * ∑ i : Fin n,
        (if d i.castSucc then 1 else 0) * (if d i.succ then 1 else 0) *
          (if b i.succ then 0 else 1) := by
  apply IndelMoments.conditional_two_moment <;> assumption

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem exact_one_moment (m : ℕ) (p rho u : ℝ) :
    fullOneMoment m p rho u = (m : ℝ) * momentOne p rho := by
  apply IndelMoments.exact_one_moment <;> assumption

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem exact_two_moment (n : ℕ) (p rho u : ℝ) :
    fullTwoMoment n p rho u = (n : ℝ) * momentTwo p rho u := by
  apply IndelMoments.exact_two_moment <;> assumption

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem exact_length_moment (m : ℕ) (p u : ℝ) :
    fullLengthMoment m p u = (m : ℝ) * lengthRatio p u := by
  apply IndelMoments.exact_length_moment <;> assumption

/-- Theorem 7: observed-ancestor inverse and complete image. -/
theorem recovered_parameters (p rho u : ℝ) (hp : p ≠ 0) (hr : rho ≠ 0) :
    recoveredInsertion (momentOne p rho) (momentTwo p rho u) = u ∧
    recoveredSurvival (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = p ∧
    recoveredCorrelation (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = rho := by
  apply IndelMoments.recovered_parameters <;> assumption

/-- Theorem 7: observed-ancestor inverse and complete image. -/
theorem moment_map_injective {p rho u p' rho' u' : ℝ}
    (hp : p ≠ 0) (hr : rho ≠ 0) (hp' : p' ≠ 0) (hr' : rho' ≠ 0)
    (ha : momentOne p rho = momentOne p' rho')
    (hb : momentTwo p rho u = momentTwo p' rho' u')
    (hc : lengthRatio p u = lengthRatio p' u') :
    p = p' ∧ rho = rho' ∧ u = u' := by
  apply IndelMoments.moment_map_injective <;> assumption

/-- Theorem 7: observed-ancestor inverse and complete image. -/
theorem moments_feasible {p rho u : ℝ} (h : Admissible p rho u) :
    FeasibleMoments (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) := by
  apply IndelMoments.moments_feasible <;> assumption

/-- Theorem 7: observed-ancestor inverse and complete image. -/
theorem feasible_recovery {a b r : ℝ} (h : FeasibleMoments a b r) :
    Admissible (recoveredSurvival a b r) (recoveredCorrelation a b r)
      (recoveredInsertion a b) ∧
    momentOne (recoveredSurvival a b r) (recoveredCorrelation a b r) = a ∧
    momentTwo (recoveredSurvival a b r) (recoveredCorrelation a b r)
      (recoveredInsertion a b) = b ∧
    lengthRatio (recoveredSurvival a b r) (recoveredInsertion a b) = r := by
  apply IndelMoments.feasible_recovery <;> assumption

/-- Theorem 7: observed-ancestor inverse and complete image. -/
theorem feasible_iff_exists {a b r : ℝ} :
    FeasibleMoments a b r ↔ ∃ p rho u : ℝ, Admissible p rho u ∧
      momentOne p rho = a ∧ momentTwo p rho u = b ∧ lengthRatio p u = r := by
  apply IndelMoments.feasible_iff_exists <;> assumption

/-- Lemma 2: exact two-leaf finite probability bridge. -/
theorem two_leaf_window_moment {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho₁ rho₂ : ℝ) (W₁ W₂ : Window I J) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      windowSignal W₁ x e₁ z₁ * windowSignal W₂ x e₂ z₂) =
      if W₁.original = W₂.original ∧ W₁.inserted = ∅ ∧ W₂.inserted = ∅
      then (rho₁ * rho₂) ^ W₁.original.card else 0 := by
  apply IndelMoments.two_leaf_window_moment <;> assumption

/-- Lemma 2: arbitrary finite weighted window collections. -/
theorem two_leaf_conditional_cross_moment {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho₁ rho₂ : ℝ) (a : A → Window I J) (b : B → Window I J)
    (v : A → ℝ) (w : B → ℝ) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      targetSignal a v x e₁ z₁ * targetSignal b w x e₂ z₂) =
      ∑ i, ∑ j, (v i * w j) *
        (if (a i).original = (b j).original ∧
          (a i).inserted = ∅ ∧ (b j).inserted = ∅
        then (rho₁ * rho₂) ^ (a i).original.card else 0) := by
  apply IndelMoments.two_leaf_conditional_cross_moment <;> assumption

/-- Theorem 4 proof: all actual overlapping two-mer windows. -/
theorem two_leaf_conditional_two {m : ℕ} (rho₁ rho₂ : ℝ)
    (d₁ b₁ d₂ b₂ : Fin m → Bool) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      twoProfile d₁ b₁ x e₁ z₁ * twoProfile d₂ b₂ x e₂ z₂) =
      (rho₁ * rho₂) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
        adjacentWeight d₁ b₁ (i, true) (j, true) *
          adjacentWeight d₂ b₂ (i, true) (j, true) := by
  apply IndelMoments.two_leaf_conditional_two <;> assumption

/-- Lemma 3: exact adjacency across arbitrary shared deletion gaps. -/
theorem adjacent_originals_gap_iff {m : ℕ} (d b : Fin m → Bool)
    (i j : Fin m) (hij : i < j) :
    Adjacent d b (i, true) (j, true) ↔
      d i = true ∧ d j = true ∧
        (∀ k ∈ Finset.Ioo i j, d k = false) ∧
        (∀ k ∈ Finset.Ioc i j, b k = false) := by
  apply IndelMoments.adjacent_originals_gap_iff <;> assumption

/-- Lemma 3: finite Bernoulli probability of actual adjacency. -/
theorem history_adjacent_gap {m : ℕ} (p u : ℝ)
    (i j : Fin m) (hij : i < j) :
    historyAverage p u (fun d b => adjacentWeight d b (i, true) (j, true)) =
      p ^ 2 * (1 - p) ^ (j.val - i.val - 1) * (1 - u) ^ (j.val - i.val) := by
  apply IndelMoments.history_adjacent_gap <;> assumption

/-- Theorem 4: exact hidden-ancestor first cross moment. -/
theorem two_leaf_exact_one (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) :
    leafOneMoment m p₁ rho₁ u₁ p₂ rho₂ u₂ =
      (m : ℝ) * leafAmplitude p₁ rho₁ p₂ rho₂ := by
  apply IndelMoments.two_leaf_exact_one <;> assumption

/-- Theorem 4: exact hidden-ancestor second cross moment. -/
theorem two_leaf_exact_two (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) :
    leafTwoMoment m p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafAmplitude p₁ rho₁ p₂ rho₂ ^ 2 * leafNoInsertion u₁ u₂ *
        gapPolynomial m (leafSharedGap p₁ u₁ p₂ u₂) := by
  apply IndelMoments.two_leaf_exact_two <;> assumption

/-- Theorem 4: positive finite gap polynomial for m at least two. -/
theorem gap_polynomial_positive (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    0 < gapPolynomial (n + 2) d := by
  apply IndelMoments.gap_polynomial_positive <;> assumption

/-- Theorem 1 proof: three positive factors from pair products. -/
theorem positive_triple_products_injective (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (h₁₂ : a₁ * a₂ = b₁ * b₂) (h₁₃ : a₁ * a₃ = b₁ * b₃)
    (h₂₃ : a₂ * a₃ = b₂ * b₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  apply IndelMoments.positive_triple_products_injective <;> assumption

/-- Theorem 4 proof: actual emitted-length second moment. -/
theorem exact_length_second_moment (m : ℕ) (p u : ℝ) :
    fullLengthSecondMoment m p u =
      (m : ℝ) * lengthVarianceRatio p u + ((m : ℝ) * lengthRatio p u) ^ 2 := by
  apply IndelMoments.exact_length_second_moment <;> assumption

/-- Theorem 4: actual emitted-length variance. -/
theorem exact_length_variance (m : ℕ) (p u : ℝ) :
    fullLengthVariance m p u = (m : ℝ) * lengthVarianceRatio p u := by
  apply IndelMoments.exact_length_variance <;> assumption

/-- Theorem 5: complete unordered length-root characterization. -/
theorem length_moments_unordered_iff {p u q v : ℝ} :
    (lengthRatio p u = lengthRatio q v ∧
      lengthVarianceRatio p u = lengthVarianceRatio q v) ↔
    ((q = p ∧ v = u) ∨ (q = u ∧ v = p)) := by
  apply IndelMoments.length_moments_unordered_iff <;> assumption

/-- Theorem 5: actual length observations identify unordered roots. -/
theorem length_observations_unordered_iff (m : ℕ) (hm : 0 < m)
    (p u q v : ℝ) :
    (fullLengthMoment m p u = fullLengthMoment m q v ∧
      fullLengthVariance m p u = fullLengthVariance m q v) ↔
    ((q = p ∧ v = u) ∨ (q = u ∧ v = p)) := by
  apply IndelMoments.length_observations_unordered_iff <;> assumption

/-- Theorems 1 and 5 proof: shared gap is determined by lengths. -/
theorem shared_gap_determined {p₁ u₁ p₂ u₂ q₁ v₁ q₂ v₂ : ℝ}
    (hs₁ : lengthRatio p₁ u₁ = lengthRatio q₁ v₁)
    (hv₁ : lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁)
    (hs₂ : lengthRatio p₂ u₂ = lengthRatio q₂ v₂)
    (hv₂ : lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂) :
    leafSharedGap p₁ u₁ p₂ u₂ = leafSharedGap q₁ v₁ q₂ v₂ := by
  apply IndelMoments.shared_gap_determined <;> assumption

/-- Theorem 5: actual moments identify insertion and amplitude products. -/
theorem leaf_observation_invariants (n : ℕ)
    {p₁ rho₁ u₁ p₂ rho₂ u₂ q₁ sigma₁ v₁ q₂ sigma₂ v₂ : ℝ}
    (ha : leafAmplitude p₁ rho₁ p₂ rho₂ ≠ 0)
    (hd : 0 ≤ leafSharedGap p₁ u₁ p₂ u₂)
    (hs₁ : lengthRatio p₁ u₁ = lengthRatio q₁ v₁)
    (hv₁ : lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁)
    (hs₂ : lengthRatio p₂ u₂ = lengthRatio q₂ v₂)
    (hv₂ : lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂)
    (hc₁ : leafOneMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafOneMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂)
    (hc₂ : leafTwoMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafTwoMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂) :
    leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂ ∧
      leafAmplitude p₁ rho₁ p₂ rho₂ = leafAmplitude q₁ sigma₁ q₂ sigma₂ := by
  apply IndelMoments.leaf_observation_invariants <;> assumption

/-- Theorem 5: complete two-leaf observation equivalence. -/
theorem leaf_observation_equivalence (n : ℕ)
    {p₁ rho₁ u₁ p₂ rho₂ u₂ q₁ sigma₁ v₁ q₂ sigma₂ v₂ : ℝ}
    (ha : leafAmplitude p₁ rho₁ p₂ rho₂ ≠ 0)
    (hd : 0 ≤ leafSharedGap p₁ u₁ p₂ u₂) :
    (lengthRatio p₁ u₁ = lengthRatio q₁ v₁ ∧
      lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁ ∧
      lengthRatio p₂ u₂ = lengthRatio q₂ v₂ ∧
      lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂ ∧
      leafOneMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
        leafOneMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂ ∧
      leafTwoMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
        leafTwoMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂) ↔
    (((q₁ = p₁ ∧ v₁ = u₁) ∨ (q₁ = u₁ ∧ v₁ = p₁)) ∧
      ((q₂ = p₂ ∧ v₂ = u₂) ∨ (q₂ = u₂ ∧ v₂ = p₂)) ∧
      leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂ ∧
      leafAmplitude p₁ rho₁ p₂ rho₂ = leafAmplitude q₁ sigma₁ q₂ sigma₂) := by
  apply IndelMoments.leaf_observation_equivalence <;> assumption

/-- Theorem 5: nontrivial nonboundary ambiguity requires both swaps. -/
theorem nonboundary_label_classification {p₁ u₁ p₂ u₂ q₁ v₁ q₂ v₂ : ℝ}
    (hu₁ : u₁ ≠ 1) (hu₂ : u₂ ≠ 1)
    (h₁ : (q₁ = p₁ ∧ v₁ = u₁) ∨ (q₁ = u₁ ∧ v₁ = p₁))
    (h₂ : (q₂ = p₂ ∧ v₂ = u₂) ∨ (q₂ = u₂ ∧ v₂ = p₂))
    (hH : leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂) :
    (q₁ = p₁ ∧ v₁ = u₁ ∧ q₂ = p₂ ∧ v₂ = u₂) ∨
      (q₁ = u₁ ∧ v₁ = p₁ ∧ q₂ = u₂ ∧ v₂ = p₂ ∧
        leafNoInsertion u₁ u₂ = (1 - p₁) * (1 - p₂)) := by
  apply IndelMoments.nonboundary_label_classification <;> assumption

/-- Theorem 5: substitution product for each retained labeling. -/
theorem correlation_product_recovered (p₁ rho₁ p₂ rho₂ : ℝ)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    leafAmplitude p₁ rho₁ p₂ rho₂ / (p₁ * p₂) = rho₁ * rho₂ := by
  apply IndelMoments.correlation_product_recovered <;> assumption

/-- Theorem 5: exact positive correlation-product feasibility. -/
theorem positive_correlation_factorization (r : ℝ) :
    (∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ a * b = r) ↔
      0 < r ∧ r ≤ 1 := by
  apply IndelMoments.positive_correlation_factorization <;> assumption

/-- Proposition 6: equal observables with unequal substitution products. -/
theorem two_leaf_observational_collision (m : ℕ) :
    fullLengthMoment m (4 / 5) (3 / 5) = fullLengthMoment m (3 / 5) (4 / 5) ∧
    fullLengthVariance m (4 / 5) (3 / 5) = fullLengthVariance m (3 / 5) (4 / 5) ∧
    fullLengthMoment m (1 / 5) (3 / 5) = fullLengthMoment m (3 / 5) (1 / 5) ∧
    fullLengthVariance m (1 / 5) (3 / 5) = fullLengthVariance m (3 / 5) (1 / 5) ∧
    leafOneMoment m (4 / 5) 1 (3 / 5) (1 / 5) 1 (3 / 5) =
      leafOneMoment m (3 / 5) 1 (4 / 5) (3 / 5) (4 / 9) (1 / 5) ∧
    leafTwoMoment m (4 / 5) 1 (3 / 5) (1 / 5) 1 (3 / 5) =
      leafTwoMoment m (3 / 5) 1 (4 / 5) (3 / 5) (4 / 9) (1 / 5) ∧
    (1 : ℝ) * 1 ≠ 1 * (4 / 9) := by
  apply IndelMoments.two_leaf_observational_collision <;> assumption

/-- Theorem 1: all nine hidden-ancestor star parameters identified. -/
theorem three_leaf_star_identifiable (n : ℕ)
    (p rho u q sigma v : Fin 3 → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (hrho : ∀ i, 0 < rho i ∧ rho i ≤ 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i < 1)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (hsigma : ∀ i, 0 < sigma i ∧ sigma i ≤ 1)
    (hv : ∀ i, 0 ≤ v i ∧ v i < 1)
    (hmean : ∀ i, fullLengthMoment (n + 2) (p i) (u i) =
      fullLengthMoment (n + 2) (q i) (v i))
    (hvariance : ∀ i, fullLengthVariance (n + 2) (p i) (u i) =
      fullLengthVariance (n + 2) (q i) (v i))
    (hone : ∀ i j, i < j →
      leafOneMoment (n + 2) (p i) (rho i) (u i) (p j) (rho j) (u j) =
        leafOneMoment (n + 2) (q i) (sigma i) (v i) (q j) (sigma j) (v j))
    (htwo : ∀ i j, i < j →
      leafTwoMoment (n + 2) (p i) (rho i) (u i) (p j) (rho j) (u j) =
        leafTwoMoment (n + 2) (q i) (sigma i) (v i) (q j) (sigma j) (v j)) :
    (∀ i, p i = q i) ∧ (∀ i, rho i = sigma i) ∧ (∀ i, u i = v i) := by
  apply IndelMoments.three_leaf_star_identifiable <;> assumption

end

end IndelMomentsChallenge
