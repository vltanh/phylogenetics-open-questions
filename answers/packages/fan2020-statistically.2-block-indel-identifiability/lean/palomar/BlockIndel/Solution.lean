import BlockIndel.Main

/-! Exact Challenge targets, proved by the project library. No admissions. -/

namespace BlockIndelChallenge

open BlockIndel Set Filter
open scoped Topology

variable {S : Type*} [DecidableEq S] {G : EventGenerator S}

theorem bounded_powers (height : S → ℕ) (Q : S → Packet S) (M B : ℕ) (v : Packet S)
    (hv : BoundedBy height M v)
    (hQ : ∀ x e, e ∈ Q x → height e.1 ≤ height x + B) (k : ℕ) :
    BoundedBy height (M + k * B) (powers Q v k) := by
  exact BlockIndel.bounded_powers height Q M B v hv hQ k

theorem powers_variation_product {G : EventGenerator S} {C : ℝ} {B M : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v) (k : ℕ) :
    variation (powers G.row v k) ≤ variation v * growthProduct C M B k := by
  exact BlockIndel.powers_variation_product hG v hv k

theorem powers_variation_factorial {G : EventGenerator S} {C : ℝ} {B M : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v) (k : ℕ) :
    variation (powers G.row v k) ≤
      variation v * derivativeScale C M B ^ k * (k.factorial : ℝ) := by
  exact BlockIndel.powers_variation_factorial hG v hv k

theorem evolve_hasDerivAt (P : Transition G) (v : Packet S) {t : ℝ}
    (ht : 0 < t) (y : S) :
    HasDerivAt (fun u => evolve P v u y) (evolve P (step G.row v) t y) t := by
  exact BlockIndel.evolve_hasDerivAt P v ht y

theorem evolve_continuous_zero (P : Transition G) (v : Packet S) (y : S) :
    ContinuousWithinAt (fun t => evolve P v t y) (Ici 0) 0 := by
  exact BlockIndel.evolve_continuous_zero P v y

theorem evolve_contDiffOn (P : Transition G) (v : Packet S) (y : S) (n : ℕ) :
    ContDiffOn ℝ n (fun t => evolve P v t y) (Ioi 0) := by
  exact BlockIndel.evolve_contDiffOn P v y n

theorem evolve_iteratedDeriv (P : Transition G) (v : Packet S) (y : S) (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (fun u => evolve P v u y) t = evolve P (powers G.row v k) t y := by
  exact BlockIndel.evolve_iteratedDeriv P v y k ht

theorem evolve_derivative_bound (P : Transition G) {C : ℝ} {M B : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v)
    (y : S) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    |iteratedDeriv k (fun u => evolve P v u y) t| ≤
      variation v * derivativeScale C M B ^ k * (k.factorial : ℝ) := by
  exact BlockIndel.evolve_derivative_bound P hG v hv y k ht

theorem evolve_chapman (P : Transition G) (v : Packet S) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (y : S) :
    evolve P v (t + s) y = ∑' z, evolve P v t z * P.p s z y := by
  exact BlockIndel.evolve_chapman P v ht hs y

theorem evolve_zero_future (P : Transition G) (v : Packet S) {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ y, evolve P v T y = 0) {t : ℝ} (ht : T ≤ t) (y : S) :
    evolve P v t y = 0 := by
  exact BlockIndel.evolve_zero_future P v hT hzero ht y

theorem backward_uniqueness {f : ℝ → ℝ} {A D T : ℝ}
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Ioi 0))
    (hcont : ContinuousWithinAt f (Ici 0) 0)
    (hA : 0 ≤ A) (hD : 0 < D)
    (hbound : ∀ k : ℕ, ∀ t, 0 < t →
      |iteratedDeriv k f t| ≤ A * D ^ k * (k.factorial : ℝ))
    (hzero : ∀ t, 0 < t → T ≤ t → f t = 0) : f 0 = 0 := by
  exact BlockIndel.backward_uniqueness hf hcont hA hD hbound hzero

theorem finite_signed_injective_bounded (P : Transition G) {C : ℝ} {B M : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v)
    {T : ℝ} (hT : 0 ≤ T) (hzero : ∀ y, evolve P v T y = 0) :
    ∀ y, coefficient v y = 0 := by
  exact BlockIndel.finite_signed_injective_bounded P hG v hv hT hzero

theorem finite_signed_injective (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) (v : Packet S) {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ y, evolve P v T y = 0) : ∀ y, coefficient v y = 0 := by
  exact BlockIndel.finite_signed_injective P hG v hT hzero

theorem finite_initial_laws_identifiable (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) (v w : Packet S) {T : ℝ} (hT : 0 ≤ T)
    (heq : ∀ y, evolve P v T y = evolve P w T y) :
    ∀ y, coefficient v y = coefficient w y := by
  exact BlockIndel.finite_initial_laws_identifiable P hG v w hT heq

theorem initial_state_identifiable (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) {T : ℝ} (hT : 0 ≤ T) {x z : S}
    (heq : ∀ y, P.p T x y = P.p T z y) : x = z := by
  exact BlockIndel.initial_state_identifiable P hG hT heq

theorem distinct_initial_states_separated (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) {T : ℝ} (hT : 0 ≤ T) {x z : S} (hxz : x ≠ z) :
    ∃ y, P.p T x y ≠ P.p T z y := by
  exact BlockIndel.distinct_initial_states_separated P hG hT hxz

theorem finite_observation_separation (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) {T : ℝ} (hT : 0 ≤ T) (K : Finset S) :
    ∃ F : Finset S, ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
      ∃ y ∈ F, P.p T x y ≠ P.p T z y := by
  exact BlockIndel.finite_observation_separation P hG hT K

end BlockIndelChallenge
