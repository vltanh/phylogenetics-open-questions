import ShortEdge.Sharp

namespace ShortEdge
open Finset

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Half weight for an excluded truth with a singleton output, full weight
for an excluded truth with any other output. This is a literal set statistic. -/
def effectiveIndicator (s : A) (S : Finset A) : ℝ :=
  if s ∈ S then 0 else if S.card = 1 then 1 / 2 else 1

def effectiveExclusion (P : Law (Finset A)) (s : A) : ℝ :=
  expectation P (effectiveIndicator s)

def effectiveTransport (p d c : ℝ) : ℝ := (1 - p) * c + p * (1 + d) / 2

theorem uniformReward_nonneg (s : A) (S : Finset A) : 0 ≤ uniformReward s S := by
  dsimp [uniformReward]
  split_ifs <;> positivity

theorem effective_indicator_bounds (s : A) (S : Finset A) :
    0 ≤ effectiveIndicator s S ∧ effectiveIndicator s S ≤ exclusionIndicator s S := by
  by_cases hm : s ∈ S <;> by_cases hc : S.card = 1 <;>
    norm_num [effectiveIndicator, exclusionIndicator, indicator, hm, hc]

/-- Under a changed parent state, half the mass can be bounded trivially and
the other half is charged to failure relative to the actual child state. -/
theorem effective_indicator_changed (s t : A) (S : Finset A) :
    effectiveIndicator s S ≤ (1 + failureIndicator t S) / 2 := by
  by_cases hS : S = {t}
  · subst S
    by_cases he : s = t <;>
      norm_num [effectiveIndicator, failureIndicator, indicator, he]
  · have hh := (effective_indicator_bounds s S).2.trans (indicator_le_one (s ∉ S))
    simpa [failureIndicator, indicator, hS] using hh

theorem effective_bounds (P : Law (Finset A)) (s : A) :
    0 ≤ effectiveExclusion P s ∧ effectiveExclusion P s ≤ failure P s ∧
      failure P s ≤ 1 := by
  have he : effectiveExclusion P s ≤ exclusion P s :=
    expectation_mono P fun S => (effective_indicator_bounds s S).2
  exact ⟨expectation_nonneg P (fun S => (effective_indicator_bounds s S).1),
    he.trans (error_bounds P s).2.1, (error_bounds P s).2.2⟩

theorem expectation_two_level_bound {B : Type*} [Fintype B] [DecidableEq B]
    (P : Law B) (a : B) (f : B → ℝ) (lo hi : ℝ)
    (ha : f a ≤ lo) (hf : ∀ b, f b ≤ hi) :
    expectation P f ≤ P.weight a * lo + (1 - P.weight a) * hi := by
  have hup : expectation P f ≤ expectation P (fun b => if b = a then lo else hi) := by
    apply expectation_mono
    intro b
    by_cases hb : b = a
    · simpa [hb] using ha
    · simpa [hb] using hf b
  have heq : expectation P (fun b => if b = a then lo else hi) =
      P.weight a * lo + (1 - P.weight a) * hi := by
    have he : (fun b => (if b = a then lo else hi : ℝ)) =
        (fun b => hi + if b = a then lo - hi else 0) := by
      funext b
      split_ifs <;> ring
    rw [he, expectation_add, expectation_const]
    simp [expectation] <;> ring
  exact hup.trans_eq heq

theorem transport_effective (K : Kernel A) (P : A → Law (Finset A)) (s : A)
    {p d c : ℝ} (hK : ChannelBound p K) (hbox : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1)
    (hP : ∀ t, failure (P t) t ≤ d ∧ exclusion (P t) t ≤ c) :
    effectiveExclusion (edgeLaw K P s) s ≤ effectiveTransport p d c := by
  have hdiag : effectiveExclusion (P s) s ≤ c := by
    have h := expectation_mono (P s) fun S => (effective_indicator_bounds s S).2
    exact h.trans (hP s).2
  have hall : ∀ t, effectiveExclusion (P t) s ≤ (1 + d) / 2 := by
    intro t
    have h := expectation_mono (P t) fun S => effective_indicator_changed s t S
    have he : expectation (P t) (fun S => (1 + failureIndicator t S) / 2) =
        (1 + failure (P t) t) / 2 := by
      simp only [div_eq_mul_inv, expectation_mul_const, expectation_add,
        expectation_const, failure]
    rw [he] at h
    exact h.trans (by linarith [(hP t).1])
  have hh := expectation_two_level_bound (K s) s
    (fun t => effectiveExclusion (P t) s) c ((1 + d) / 2) hdiag hall
  have hgap : 0 ≤ (1 + d) / 2 - c := by linarith [hbox.2.1, hbox.2.2]
  have hm := mul_nonneg (sub_nonneg.mpr (hK s)) hgap
  rw [effectiveExclusion, edgeLaw, expectation_bind]
  change expectation (K s) (fun t => effectiveExclusion (P t) s) ≤ _
  dsimp [effectiveTransport]
  nlinarith

theorem effective_transport_box {p d c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hbox : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1) :
    0 ≤ effectiveTransport p d c ∧ effectiveTransport p d c ≤ transported p d ∧
      transported p d ≤ 1 := by
  have hd0 : 0 ≤ d := hbox.1.trans hbox.2.1
  have hpcom : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hm₁ := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hbox.2.1)
  have hm₂ := mul_nonneg hp0 (sub_nonneg.mpr hbox.2.2)
  refine ⟨?_, ?_, (transported_unit hp0 hp1 hd0 hbox.2.2).2⟩
  · dsimp [effectiveTransport]
    have hc := hbox.1
    positivity
  · dsimp [effectiveTransport, transported]
    nlinarith

theorem singleton_uniform_risk (s : A) (T : Finset A) :
    1 - uniformReward s (fitch {s} T) ≤ effectiveIndicator s T := by
  by_cases hm : s ∈ T
  · simp [fitch_singleton_left s hm, uniformReward, effectiveIndicator, hm]
  · by_cases hc : T.card = 1
    · norm_num [fitch, singleton_inter_of_notMem hm, singleton_union,
        uniformReward, effectiveIndicator, hm, hc]
    · have h := uniformReward_nonneg s (fitch {s} T)
      simp only [effectiveIndicator, if_neg hm, if_neg hc]
      linarith

/-- A pointwise bound on actual uniformly broken ties, not on an assumed
summary recurrence. Singleton wrong outputs cost one half, not one. -/
theorem uniform_risk_indicator_bound (s : A) (S T : Finset A) :
    1 - uniformReward s (fitch S T) ≤
      mergeFailure (failureIndicator s S) (effectiveIndicator s S)
        (failureIndicator s T) (effectiveIndicator s T) := by
  by_cases hS : S = {s}
  · subst S
    simpa [mergeFailure, failureIndicator, effectiveIndicator, indicator]
      using singleton_uniform_risk s T
  · by_cases hT : T = {s}
    · subst T
      rw [fitch_comm]
      simpa [mergeFailure, failureIndicator, effectiveIndicator, indicator]
        using singleton_uniform_risk s S
    · have h := uniformReward_nonneg s (fitch S T)
      simp only [mergeFailure, failureIndicator, indicator, ne_eq, hS, hT, not_false_eq_true, ite_true]
      linarith

theorem merge_uniform_risk_bound (P Q : Law (Finset A)) (s : A) :
    1 - accuracy (mergeLaw P Q) s ≤
      mergeFailure (failure P s) (effectiveExclusion P s)
        (failure Q s) (effectiveExclusion Q s) := by
  have he : 1 - accuracy (mergeLaw P Q) s =
      expectation P (fun S => expectation Q (fun T => 1 - uniformReward s (fitch S T))) := by
    rw [accuracy, mergeLaw, expectation_bind]
    simp_rw [expectation_bind, expectation_pure, expectation_sub, expectation_const]
  rw [he]
  calc
    expectation P (fun S => expectation Q (fun T => 1 - uniformReward s (fitch S T))) ≤
        expectation P (fun S => expectation Q (fun T =>
          mergeFailure (failureIndicator s S) (effectiveIndicator s S)
            (failureIndicator s T) (effectiveIndicator s T))) := by
      apply expectation_mono
      intro S
      exact expectation_mono Q fun T => uniform_risk_indicator_bound s S T
    _ = mergeFailure (failure P s) (effectiveExclusion P s)
        (failure Q s) (effectiveExclusion Q s) := by
      simp only [mergeFailure, expectation_add, expectation_sub, expectation_const_mul,
        expectation_mul_const, expectation_const, failure, effectiveExclusion]

theorem ordinary_envelope_refined {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) :
    mergeFailure (transported p (4 * p)) (effectiveTransport p (4 * p) (14 * p ^ 2))
      (transported p (4 * p)) (effectiveTransport p (4 * p) (14 * p ^ 2)) ≤
        p + 52 * p ^ 2 := by
  have hf : 0 ≤ 224 - 284 * p + 112 * p ^ 2 := by nlinarith [sq_nonneg p]
  apply sub_nonneg.mp
  calc
    0 ≤ p ^ 3 * (224 - 284 * p + 112 * p ^ 2) := by positivity
    _ = p + 52 * p ^ 2 -
        mergeFailure (transported p (4 * p)) (effectiveTransport p (4 * p) (14 * p ^ 2))
          (transported p (4 * p)) (effectiveTransport p (4 * p) (14 * p ^ 2)) := by
      dsimp [mergeFailure, transported, effectiveTransport]
      ring

/-- Uniformly broken Fitch ties have error at most p+52p², independently of
the alphabet, tree height, shape, or the state-dependent edge channels. -/
theorem ordinary_accuracy_refined (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - p - 52 * p ^ 2 ≤ accuracy (rootLaw T s) s := by
  cases T with
  | leaf =>
      have h : 1 - p - 52 * p ^ 2 ≤ (1 : ℝ) := by nlinarith [sq_nonneg p]
      simpa [rootLaw, accuracy, expectation_pure, uniformReward] using h
  | fork K L T U =>
      rcases hT with ⟨hK,hL,hT,hU⟩
      have hB := barrier_four hp0 hp
      have hbox : 0 ≤ 14 * p ^ 2 ∧ 14 * p ^ 2 ≤ 4 * p ∧ 4 * p ≤ 1 :=
        ⟨hB.1,hB.2.1,hB.2.2.1⟩
      have ht := fun t => uniform_errors T hp0 hp hT t
      have hu := fun t => uniform_errors U hp0 hp hU t
      have hdT := transport_error K (rootLaw T) s hK hbox.2.2 (fun t => (ht t).1)
      have hdU := transport_error L (rootLaw U) s hL hbox.2.2 (fun t => (hu t).1)
      have heT := transport_effective K (rootLaw T) s hK hbox ht
      have heU := transport_effective L (rootLaw U) s hL hbox hu
      have henv := merge_envelope
        (effective_bounds (edgeLaw K (rootLaw T) s) s)
        (effective_bounds (edgeLaw L (rootLaw U) s) s)
        hdT heT hdU heU (effective_transport_box hp0 (by linarith) hbox)
      have h := (merge_uniform_risk_bound (edgeLaw K (rootLaw T) s)
        (edgeLaw L (rootLaw U) s) s).trans henv.1
      have hb := ordinary_envelope_refined hp0 hp
      change 1 - p - 52 * p ^ 2 ≤ accuracy
        (mergeLaw (edgeLaw K (rootLaw T) s) (edgeLaw L (rootLaw U) s)) s
      linarith

theorem ordinary_accuracy_combined (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (p + 52 * p ^ 2) ≤ accuracy (rootLaw T s) s := by
  have h₁ := (uniform_errors T hp0 hp hT s).1
  have h₂ := accuracy_ge_singleton (rootLaw T s) s
  have h₃ := ordinary_accuracy_refined T hp0 hp hT s
  have h := le_min (show 1 - accuracy (rootLaw T s) s ≤ 4 * p by linarith)
    (show 1 - accuracy (rootLaw T s) s ≤ p + 52 * p ^ 2 by linarith)
  linarith

theorem poisson_ordinary_accuracy (T : Tree A) {ℓplus : ℝ}
    (hr : 2 ≤ Fintype.card A) (hℓ0 : 0 ≤ ℓplus) (hℓ : ℓplus ≤ 1 / 16)
    (hT : PoissonEdges ℓplus T) (s : A) :
    1 - min (4 * ℓplus) (ℓplus + 52 * ℓplus ^ 2) ≤ accuracy (rootLaw T s) s :=
  ordinary_accuracy_combined T hℓ0 hℓ (poisson_small_edges T hr hT) s

theorem singleton_pair_uniform_reward (a b s : A) :
    uniformReward s (fitch ({a} : Finset A) {b}) =
      (indicator (a = s) + indicator (b = s)) / 2 := by
  by_cases hab : a = b
  · subst b
    by_cases ha : a = s <;> simp_all [fitch, uniformReward, indicator] <;> norm_num <;> aesop
  · have hint : ({a} : Finset A) ∩ {b} = ∅ :=
      singleton_inter_of_notMem (by simpa using hab)
    rw [fitch, if_pos hint]
    by_cases ha : a = s <;> by_cases hb : b = s <;>
      simp_all [uniformReward, indicator] <;> norm_num <;> aesop

/-- Exact ordinary accuracy on a cherry, for arbitrary child channels. -/
theorem cherry_ordinary_accuracy (K L : Kernel A) (s : A) :
    accuracy (rootLaw (.fork K L .leaf .leaf) s) s =
      ((K s).weight s + (L s).weight s) / 2 := by
  simp only [accuracy, rootLaw, mergeLaw, edgeLaw, expectation_bind,
    expectation_pure]
  simp_rw [singleton_pair_uniform_reward]
  simp only [div_eq_mul_inv, expectation_mul_const, expectation_add, expectation_const]
  simp [expectation, indicator] <;> ring

/-- The leading coefficient one in ordinary accuracy cannot be reduced. -/
theorem cherry_ordinary_exact (K L : Kernel A) (s : A) (p : ℝ)
    (hK : (K s).weight s = 1 - p) (hL : (L s).weight s = 1 - p) :
    accuracy (rootLaw (.fork K L .leaf .leaf) s) s = 1 - p := by
  rw [cherry_ordinary_accuracy,hK,hL]
  ring

/-- Arbitrarily small binary edge probabilities rule out every smaller
uniform leading coefficient for the actual ordinary reconstruction error. -/
theorem coefficient_one_sharp (a ε : ℝ) (ha : a < 1) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < ε ∧ p ≤ 1 / 16 ∧ ∃ T : Tree Bool,
      SmallEdges p T ∧ a * p < 1 - accuracy (rootLaw T false) false := by
  let p : ℝ := min (ε / 2) (1 / 32)
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp16 : p ≤ 1 / 16 := (min_le_right _ _).trans (by norm_num)
  have hpε : p < ε := (min_le_left _ _).trans_lt (by linarith)
  have hp1 : p ≤ 1 := by linarith
  let K := binaryChannel p hp0.le hp1
  let T : Tree Bool := .fork K K .leaf .leaf
  have hK : ChannelBound p K := by
    intro b
    simp [K,binaryChannel]
  have hT : SmallEdges p T := ⟨hK,hK,trivial,trivial⟩
  have hch : accuracy (rootLaw T false) false = 1 - p := by
    apply cherry_ordinary_exact K K false p <;> simp [K,binaryChannel]
  refine ⟨p,hp0,hpε,hp16,T,hT,?_⟩
  rw [hch]
  have h := mul_pos hp0 (sub_pos.mpr ha)
  nlinarith

end
end ShortEdge
