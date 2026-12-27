import ShortEdge.Accuracy

namespace ShortEdge

open Finset

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

-- TARGET paper_transport_failure
theorem paper_transport_failure (K : Kernel A) (P : A → Law (Finset A)) (s : A)
    {p d : ℝ} (hK : ChannelBound p K) (hd : d ≤ 1)
    (hP : ∀ t, failure (P t) t ≤ d) :
    failure (edgeLaw K P s) s ≤ transported p d := by
  exact transport_error K P s hK hd hP
-- END TARGET

-- TARGET paper_transport_exclusion
theorem paper_transport_exclusion (K : Kernel A) (P : A → Law (Finset A)) (s : A)
    {p c : ℝ} (hK : ChannelBound p K) (hc : c ≤ 1)
    (hP : ∀ t, exclusion (P t) t ≤ c) :
    exclusion (edgeLaw K P s) s ≤ transported p c := by
  exact transport_exclusion K P s hK hc hP
-- END TARGET

-- TARGET paper_merge_bounds
theorem paper_merge_bounds (P Q : Law (Finset A)) (s : A) :
    failure (mergeLaw P Q) s ≤
      mergeFailure (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) ∧
    exclusion (mergeLaw P Q) s ≤
      mergeExclusion (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
  exact ⟨merge_failure_bound P Q s, merge_exclusion_bound P Q s⟩
-- END TARGET

-- TARGET paper_merge_monotone
theorem paper_merge_monotone {d₁ c₁ d₂ c₂ d c : ℝ}
    (h₁ : 0 ≤ c₁ ∧ c₁ ≤ d₁ ∧ d₁ ≤ 1) (h₂ : 0 ≤ c₂ ∧ c₂ ≤ d₂ ∧ d₂ ≤ 1)
    (hd₁ : d₁ ≤ d) (hc₁ : c₁ ≤ c) (hd₂ : d₂ ≤ d) (hc₂ : c₂ ≤ c)
    (h : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1) :
    mergeFailure d₁ c₁ d₂ c₂ ≤ mergeFailure d c d c ∧
    mergeExclusion d₁ c₁ d₂ c₂ ≤ mergeExclusion d c d c := by
  exact merge_envelope h₁ h₂ hd₁ hc₁ hd₂ hc₂ h
-- END TARGET

-- TARGET paper_barrier
theorem paper_barrier (T : Tree A) {p d c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB : Barrier p d c) (hT : SmallEdges p T) :
    ∀ s, failure (rootLaw T s) s ≤ d ∧ exclusion (rootLaw T s) s ≤ c := by
  exact tree_barrier T hp0 hp1 hB hT
-- END TARGET

-- TARGET paper_numeric_certificate
theorem paper_numeric_certificate {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) :
    Barrier p (4 * p) (14 * p ^ 2) ∧
    mergeFailure (transported p (4 * p)) (transported p (14 * p ^ 2))
      (transported p (4 * p)) (transported p (14 * p ^ 2)) ≤ 2 * p + 43 * p ^ 2 := by
  exact ⟨barrier_four hp0 hp, envelope_refined hp0 hp⟩
-- END TARGET

-- TARGET paper_uniform_errors
theorem paper_uniform_errors (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    failure (rootLaw T s) s ≤ 4 * p ∧ exclusion (rootLaw T s) s ≤ 14 * p ^ 2 := by
  exact uniform_errors T hp0 hp hT s
-- END TARGET

-- TARGET paper_refined_failure
theorem paper_refined_failure (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    failure (rootLaw T s) s ≤ 2 * p + 43 * p ^ 2 := by
  exact refined_failure T hp0 hp hT s
-- END TARGET

-- TARGET paper_uniform_accuracy
theorem paper_uniform_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤ accuracy (rootLaw T s) s := by
  exact uniform_accuracy T hp0 hp hT s
-- END TARGET

-- TARGET paper_arbitrary_tie_accuracy
theorem paper_arbitrary_tie_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) (R : Finset A → Law A)
    (hR : (R {s}).weight s = 1) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤
      expectation (rootLaw T s) (fun S => (R S).weight s) := by
  exact arbitrary_tie_accuracy T hp0 hp hT s R hR
-- END TARGET

-- TARGET paper_poisson_edge
theorem paper_poisson_edge {r : ℕ} (hr : 2 ≤ r) (ℓ : ℝ) :
    poissonChange r ℓ ≤ ℓ := by
  exact poissonChange_le_length hr ℓ
-- END TARGET

-- TARGET paper_poisson_accuracy
theorem paper_poisson_accuracy (T : Tree A) {ℓplus : ℝ} (hr : 2 ≤ Fintype.card A)
    (hℓ0 : 0 ≤ ℓplus) (hℓ : ℓplus ≤ 1 / 16) (hT : PoissonEdges ℓplus T) (s : A) :
    1 - min (4 * ℓplus) (2 * ℓplus + 43 * ℓplus ^ 2) ≤ accuracy (rootLaw T s) s := by
  exact poisson_accuracy T hr hℓ0 hℓ hT s
-- END TARGET

-- TARGET paper_poisson_global_accuracy
theorem paper_poisson_global_accuracy (T : Tree A) {ℓplus : ℝ} (hr : 2 ≤ Fintype.card A)
    (hℓ0 : 0 ≤ ℓplus) (hT : PoissonEdges ℓplus T) (s : A) :
    1 - 16 * ℓplus ≤ accuracy (rootLaw T s) s := by
  exact poisson_global_accuracy T hr hℓ0 hT s
-- END TARGET

-- TARGET paper_cherry_failure
theorem paper_cherry_failure (K L : Kernel A) (s : A) (p : ℝ)
    (hK : (K s).weight s = 1 - p) (hL : (L s).weight s = 1 - p) :
    failure (rootLaw (.fork K L .leaf .leaf) s) s = 2 * p - p ^ 2 := by
  exact cherry_quadratic K L s p hK hL
-- END TARGET

-- TARGET paper_optimal_linear
theorem paper_optimal_linear (a ε : ℝ) (ha : a < 2) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < ε ∧ p ≤ 1 / 16 ∧ ∃ T : Tree Bool,
      SmallEdges p T ∧ a * p < failure (rootLaw T false) false := by
  exact coefficient_two_sharp a ε ha hε
-- END TARGET

-- TARGET paper_unambiguous_accuracy
theorem paper_unambiguous_accuracy (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤
      probability (rootLaw T s) (fun S => S = {s}) := by
  rw [singleton_probability]
  exact sub_le_sub_left
    (le_min (uniform_errors T hp0 hp hT s).1 (refined_failure T hp0 hp hT s)) 1
-- END TARGET

-- TARGET paper_ordinary_refined
theorem paper_ordinary_refined (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - p - 52 * p ^ 2 ≤ accuracy (rootLaw T s) s := by
  exact ordinary_accuracy_refined T hp0 hp hT s
-- END TARGET

-- TARGET paper_ordinary_combined
theorem paper_ordinary_combined (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (p + 52 * p ^ 2) ≤ accuracy (rootLaw T s) s := by
  exact ordinary_accuracy_combined T hp0 hp hT s
-- END TARGET

-- TARGET paper_poisson_ordinary
theorem paper_poisson_ordinary (T : Tree A) {ℓplus : ℝ}
    (hr : 2 ≤ Fintype.card A) (hℓ0 : 0 ≤ ℓplus) (hℓ : ℓplus ≤ 1 / 16)
    (hT : PoissonEdges ℓplus T) (s : A) :
    1 - min (4 * ℓplus) (ℓplus + 52 * ℓplus ^ 2) ≤ accuracy (rootLaw T s) s := by
  exact poisson_ordinary_accuracy T hr hℓ0 hℓ hT s
-- END TARGET

-- TARGET paper_cherry_ordinary
theorem paper_cherry_ordinary (K L : Kernel A) (s : A) (p : ℝ)
    (hK : (K s).weight s = 1 - p) (hL : (L s).weight s = 1 - p) :
    accuracy (rootLaw (.fork K L .leaf .leaf) s) s = 1 - p := by
  exact cherry_ordinary_exact K L s p hK hL
-- END TARGET

-- TARGET paper_optimal_ordinary
theorem paper_optimal_ordinary (a ε : ℝ) (ha : a < 1) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < ε ∧ p ≤ 1 / 16 ∧ ∃ T : Tree Bool,
      SmallEdges p T ∧ a * p < 1 - accuracy (rootLaw T false) false := by
  exact coefficient_one_sharp a ε ha hε
-- END TARGET

end

end ShortEdge
