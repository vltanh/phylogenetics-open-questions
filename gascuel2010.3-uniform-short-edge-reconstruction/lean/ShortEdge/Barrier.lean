import ShortEdge.Fitch

namespace ShortEdge

open Finset

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem fork_envelope (K L : Kernel A) (T U : Tree A) (s : A) {p d c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hbox : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1)
    (hK : ChannelBound p K) (hL : ChannelBound p L)
    (hT : ∀ t, failure (rootLaw T t) t ≤ d ∧ exclusion (rootLaw T t) t ≤ c)
    (hU : ∀ t, failure (rootLaw U t) t ≤ d ∧ exclusion (rootLaw U t) t ≤ c) :
    failure (rootLaw (.fork K L T U) s) s ≤
      mergeFailure (transported p d) (transported p c) (transported p d) (transported p c) ∧
    exclusion (rootLaw (.fork K L T U) s) s ≤
      mergeExclusion (transported p d) (transported p c) (transported p d) (transported p c) := by
  have hc1 : c ≤ 1 := hbox.2.1.trans hbox.2.2
  have hd0 : 0 ≤ d := hbox.1.trans hbox.2.1
  have hdT := transport_error K (rootLaw T) s hK hbox.2.2 (fun t => (hT t).1)
  have hcT := transport_exclusion K (rootLaw T) s hK hc1 (fun t => (hT t).2)
  have hdU := transport_error L (rootLaw U) s hL hbox.2.2 (fun t => (hU t).1)
  have hcU := transport_exclusion L (rootLaw U) s hL hc1 (fun t => (hU t).2)
  have htrans : 0 ≤ transported p c ∧ transported p c ≤ transported p d ∧
      transported p d ≤ 1 :=
    ⟨(transported_unit hp0 hp1 hbox.1 hc1).1,
      transported_mono hp1 hbox.2.1, (transported_unit hp0 hp1 hd0 hbox.2.2).2⟩
  have henv := merge_envelope
    (error_bounds (edgeLaw K (rootLaw T) s) s)
    (error_bounds (edgeLaw L (rootLaw U) s) s) hdT hcT hdU hcU htrans
  constructor
  · exact (merge_failure_bound _ _ s).trans henv.1
  · exact (merge_exclusion_bound _ _ s).trans henv.2

theorem tree_barrier (T : Tree A) {p d c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB : Barrier p d c) (hT : SmallEdges p T) :
    ∀ s, failure (rootLaw T s) s ≤ d ∧ exclusion (rootLaw T s) s ≤ c := by
  revert hT
  induction T with
  | leaf =>
      intro _ s
      have hd0 : 0 ≤ d := hB.1.trans hB.2.1
      simpa [rootLaw, failure, exclusion, expectation_pure, failureIndicator,
        exclusionIndicator, indicator] using And.intro hd0 hB.1
  | fork K L T U ihT ihU =>
      intro hT
      rcases hT with ⟨hK, hL, hT, hU⟩
      intro s
      have h := fork_envelope K L T U s hp0 hp1
        ⟨hB.1, hB.2.1, hB.2.2.1⟩ hK hL (ihT hT) (ihU hU)
      exact ⟨h.1.trans hB.2.2.2.1, h.2.trans hB.2.2.2.2⟩

theorem barrier_four {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) :
    Barrier p (4 * p) (14 * p ^ 2) := by
  have hp2 := mul_nonneg hp0 (sub_nonneg.mpr hp)
  have hq : 0 ≤ 1 - 16 * p := by linarith
  refine ⟨by positivity, by nlinarith, by linarith, ?_, ?_⟩
  · apply sub_nonneg.mp
    calc
      0 ≤ p * (7 * (1 - 16 * p) ^ 4 + 240 * (1 - 16 * p) ^ 3 +
          2438 * (1 - 16 * p) ^ 2 + 5384 * (1 - 16 * p) + 123) / 4096 := by
        positivity
      _ = 4 * p - mergeFailure (transported p (4 * p)) (transported p (14 * p ^ 2))
          (transported p (4 * p)) (transported p (14 * p ^ 2)) := by
        dsimp [mergeFailure, transported]
        ring
  · apply sub_nonneg.mp
    calc
      0 ≤ p ^ 2 * (49 * (1 - 16 * p) ^ 4 + 1820 * (1 - 16 * p) ^ 3 +
          21126 * (1 - 16 * p) ^ 2 + 58588 * (1 - 16 * p) + 337) / 16384 := by
        positivity
      _ = 14 * p ^ 2 - mergeExclusion (transported p (4 * p)) (transported p (14 * p ^ 2))
          (transported p (4 * p)) (transported p (14 * p ^ 2)) := by
        dsimp [mergeExclusion, transported]
        ring

theorem uniform_errors (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    failure (rootLaw T s) s ≤ 4 * p ∧ exclusion (rootLaw T s) s ≤ 14 * p ^ 2 :=
  tree_barrier T hp0 (by linarith) (barrier_four hp0 hp) hT s

theorem envelope_refined {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) :
    mergeFailure (transported p (4 * p)) (transported p (14 * p ^ 2))
      (transported p (4 * p)) (transported p (14 * p ^ 2)) ≤ 2 * p + 43 * p ^ 2 := by
  have hf : 0 ≤ 200 - 268 * p + 112 * p ^ 2 := by nlinarith [sq_nonneg p]
  apply sub_nonneg.mp
  calc
    0 ≤ p ^ 3 * (200 - 268 * p + 112 * p ^ 2) := by positivity
    _ = 2 * p + 43 * p ^ 2 -
        mergeFailure (transported p (4 * p)) (transported p (14 * p ^ 2))
          (transported p (4 * p)) (transported p (14 * p ^ 2)) := by
      dsimp [mergeFailure, transported]
      ring

theorem refined_failure (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    failure (rootLaw T s) s ≤ 2 * p + 43 * p ^ 2 := by
  cases T with
  | leaf =>
      simp only [rootLaw, failure, expectation_pure]
      simp only [failureIndicator, indicator, ne_eq, not_true_eq_false, if_false]
      positivity
  | fork K L T U =>
      rcases hT with ⟨hK, hL, hT, hU⟩
      have hB := barrier_four hp0 hp
      have h := fork_envelope K L T U s hp0 (by linarith)
        ⟨hB.1, hB.2.1, hB.2.2.1⟩ hK hL
        (fun t => uniform_errors T hp0 hp hT t) (fun t => uniform_errors U hp0 hp hU t)
      exact h.1.trans (envelope_refined hp0 hp)

theorem uniform_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤ accuracy (rootLaw T s) s := by
  have h := le_min (uniform_errors T hp0 hp hT s).1 (refined_failure T hp0 hp hT s)
  exact (sub_le_sub_left h 1).trans (accuracy_ge_singleton _ _)

theorem arbitrary_tie_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) (R : Finset A → Law A)
    (hR : (R {s}).weight s = 1) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤
      expectation (rootLaw T s) (fun S => (R S).weight s) := by
  have h := le_min (uniform_errors T hp0 hp hT s).1 (refined_failure T hp0 hp hT s)
  exact (sub_le_sub_left h 1).trans (arbitrary_tie_ge_singleton _ _ R hR)

theorem global_linear_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p)
    (hT : SmallEdges p T) (s : A) : 1 - 16 * p ≤ accuracy (rootLaw T s) s := by
  by_cases hp : p ≤ 1 / 16
  · have h := (uniform_errors T hp0 hp hT s).1
    have ha := accuracy_ge_singleton (rootLaw T s) s
    linarith
  · have ha := accuracy_nonneg (rootLaw T s) s
    linarith

theorem poissonChange_le_length {r : ℕ} (hr : 2 ≤ r) (ℓ : ℝ) :
    poissonChange r ℓ ≤ ℓ := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have hb : 0 ≤ ((r : ℝ) - 1) / r := by positivity
  have he := Real.add_one_le_exp (-((r : ℝ) / ((r : ℝ) - 1)) * ℓ)
  have hstep : 1 - Real.exp (-((r : ℝ) / ((r : ℝ) - 1)) * ℓ) ≤
      ((r : ℝ) / ((r : ℝ) - 1)) * ℓ := by linarith
  calc
    poissonChange r ℓ ≤ (((r : ℝ) - 1) / r) * (((r : ℝ) / ((r : ℝ) - 1)) * ℓ) :=
      mul_le_mul_of_nonneg_left hstep hb
    _ = ℓ := by field_simp [hr0, hr1]; ring

theorem poisson_small_edges (T : Tree A) {ℓplus : ℝ}
    (hr : 2 ≤ Fintype.card A) (hT : PoissonEdges ℓplus T) : SmallEdges ℓplus T := by
  revert hT
  induction T with
  | leaf => intro _; trivial
  | fork K L T U ihT ihU =>
      intro hT
      rcases hT with ⟨⟨ℓK, _, hℓK, hK⟩, ⟨ℓL, _, hℓL, hL⟩, hT, hU⟩
      refine ⟨?_, ?_, ihT hT, ihU hU⟩
      · intro s
        have heq := hK s s
        simp only [if_pos rfl] at heq
        rw [heq]
        have h := (poissonChange_le_length hr ℓK).trans hℓK
        linarith
      · intro s
        have heq := hL s s
        simp only [if_pos rfl] at heq
        rw [heq]
        have h := (poissonChange_le_length hr ℓL).trans hℓL
        linarith

theorem poisson_accuracy (T : Tree A) {ℓplus : ℝ} (hr : 2 ≤ Fintype.card A)
    (hℓ0 : 0 ≤ ℓplus) (hℓ : ℓplus ≤ 1 / 16) (hT : PoissonEdges ℓplus T) (s : A) :
    1 - min (4 * ℓplus) (2 * ℓplus + 43 * ℓplus ^ 2) ≤ accuracy (rootLaw T s) s :=
  uniform_accuracy T hℓ0 hℓ (poisson_small_edges T hr hT) s

theorem poisson_global_accuracy (T : Tree A) {ℓplus : ℝ} (hr : 2 ≤ Fintype.card A)
    (hℓ0 : 0 ≤ ℓplus) (hT : PoissonEdges ℓplus T) (s : A) :
    1 - 16 * ℓplus ≤ accuracy (rootLaw T s) s :=
  global_linear_accuracy T hℓ0 (poisson_small_edges T hr hT) s

end

end ShortEdge
