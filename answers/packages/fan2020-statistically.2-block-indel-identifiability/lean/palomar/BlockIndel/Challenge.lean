import Mathlib

/-! Independent benchmark specification. Each placeholder is solved in Solution.
The only imported dependency is Mathlib; the project definitions are copied verbatim. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace BlockIndel


open Set Filter
open scoped Topology

abbrev Packet (S : Type*) := List (S × ℝ)

def evaluate {S : Type*} (v : Packet S) (f : S → ℝ) : ℝ :=
  (v.map fun x => x.2 * f x.1).sum

def variation {S : Type*} (v : Packet S) : ℝ :=
  (v.map fun x => |x.2|).sum

def scale {S : Type*} (c : ℝ) (v : Packet S) : Packet S :=
  v.map fun x => (x.1, c * x.2)

def BoundedBy {S : Type*} (height : S → ℕ) (M : ℕ) (v : Packet S) : Prop :=
  ∀ x ∈ v, height x.1 ≤ M

def coefficient {S : Type*} [DecidableEq S] (v : Packet S) (y : S) : ℝ :=
  evaluate v fun x => if x = y then 1 else 0

structure EventGenerator (S : Type*) where
  height : S → ℕ
  events : S → Packet S
  rate_nonneg : ∀ x e, e ∈ events x → 0 ≤ e.2

def EventGenerator.rate {S : Type*} (G : EventGenerator S) (x : S) : ℝ :=
  ((G.events x).map Prod.snd).sum

def EventGenerator.row {S : Type*} (G : EventGenerator S) (x : S) : Packet S :=
  (x, -G.rate x) :: G.events x

def step {S : Type*} (Q : S → Packet S) (v : Packet S) : Packet S :=
  v.flatMap fun x => scale x.2 (Q x.1)

def powers {S : Type*} (Q : S → Packet S) (v : Packet S) : ℕ → Packet S
  | 0 => v
  | k + 1 => step Q (powers Q v k)

def Growth {S : Type*} (G : EventGenerator S) (C : ℝ) (B : ℕ) : Prop :=
  0 < C ∧
  (∀ x, G.rate x ≤ C * (1 + (G.height x : ℝ))) ∧
  (∀ x e, e ∈ G.events x → G.height e.1 ≤ G.height x + B)

def growthProduct (C : ℝ) (M B : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => growthProduct C M B k * (2 * C * (1 + (M : ℝ) + (k : ℝ) * B))

def derivativeScale (C : ℝ) (M B : ℕ) : ℝ :=
  2 * C * ((M : ℝ) + B + 1)

structure Transition {S : Type*} [DecidableEq S] (G : EventGenerator S) where
  p : ℝ → S → S → ℝ
  nonneg : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ p t x y
  row_sum : ∀ t, 0 ≤ t → ∀ x, HasSum (p t x) 1
  initial : ∀ x y, p 0 x y = if x = y then 1 else 0
  continuous_zero : ∀ x y, ContinuousWithinAt (fun t => p t x y) (Ici 0) 0
  chapman : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x y,
    p (t + s) x y = ∑' z, p t x z * p s z y
  backward : ∀ t, 0 < t → ∀ x y,
    HasDerivAt (fun u => p u x y)
      (evaluate (G.row x) (fun z => p t z y)) t

def evolve {S : Type*} [DecidableEq S] {G : EventGenerator S}
    (P : Transition G) (v : Packet S) (t : ℝ) (y : S) : ℝ :=
  evaluate v fun x => P.p t x y

end BlockIndel
-- END SHARED DEFINITIONS

namespace BlockIndelChallenge

open BlockIndel Set Filter
open scoped Topology

variable {S : Type*} [DecidableEq S] {G : EventGenerator S}

theorem bounded_powers (height : S → ℕ) (Q : S → Packet S) (M B : ℕ) (v : Packet S)
    (hv : BoundedBy height M v)
    (hQ : ∀ x e, e ∈ Q x → height e.1 ≤ height x + B) (k : ℕ) :
    BoundedBy height (M + k * B) (powers Q v k) := by
  sorry

theorem powers_variation_product {G : EventGenerator S} {C : ℝ} {B M : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v) (k : ℕ) :
    variation (powers G.row v k) ≤ variation v * growthProduct C M B k := by
  sorry

theorem powers_variation_factorial {G : EventGenerator S} {C : ℝ} {B M : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v) (k : ℕ) :
    variation (powers G.row v k) ≤
      variation v * derivativeScale C M B ^ k * (k.factorial : ℝ) := by
  sorry

theorem evolve_hasDerivAt (P : Transition G) (v : Packet S) {t : ℝ}
    (ht : 0 < t) (y : S) :
    HasDerivAt (fun u => evolve P v u y) (evolve P (step G.row v) t y) t := by
  sorry

theorem evolve_continuous_zero (P : Transition G) (v : Packet S) (y : S) :
    ContinuousWithinAt (fun t => evolve P v t y) (Ici 0) 0 := by
  sorry

theorem evolve_contDiffOn (P : Transition G) (v : Packet S) (y : S) (n : ℕ) :
    ContDiffOn ℝ n (fun t => evolve P v t y) (Ioi 0) := by
  sorry

theorem evolve_iteratedDeriv (P : Transition G) (v : Packet S) (y : S) (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (fun u => evolve P v u y) t = evolve P (powers G.row v k) t y := by
  sorry

theorem evolve_derivative_bound (P : Transition G) {C : ℝ} {M B : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v)
    (y : S) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    |iteratedDeriv k (fun u => evolve P v u y) t| ≤
      variation v * derivativeScale C M B ^ k * (k.factorial : ℝ) := by
  sorry

theorem evolve_chapman (P : Transition G) (v : Packet S) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (y : S) :
    evolve P v (t + s) y = ∑' z, evolve P v t z * P.p s z y := by
  sorry

theorem evolve_zero_future (P : Transition G) (v : Packet S) {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ y, evolve P v T y = 0) {t : ℝ} (ht : T ≤ t) (y : S) :
    evolve P v t y = 0 := by
  sorry

theorem backward_uniqueness {f : ℝ → ℝ} {A D T : ℝ}
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Ioi 0))
    (hcont : ContinuousWithinAt f (Ici 0) 0)
    (hA : 0 ≤ A) (hD : 0 < D)
    (hbound : ∀ k : ℕ, ∀ t, 0 < t →
      |iteratedDeriv k f t| ≤ A * D ^ k * (k.factorial : ℝ))
    (hzero : ∀ t, 0 < t → T ≤ t → f t = 0) : f 0 = 0 := by
  sorry

theorem finite_signed_injective_bounded (P : Transition G) {C : ℝ} {B M : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v)
    {T : ℝ} (hT : 0 ≤ T) (hzero : ∀ y, evolve P v T y = 0) :
    ∀ y, coefficient v y = 0 := by
  sorry

theorem finite_signed_injective (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) (v : Packet S) {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ y, evolve P v T y = 0) : ∀ y, coefficient v y = 0 := by
  sorry

theorem finite_initial_laws_identifiable (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) (v w : Packet S) {T : ℝ} (hT : 0 ≤ T)
    (heq : ∀ y, evolve P v T y = evolve P w T y) :
    ∀ y, coefficient v y = coefficient w y := by
  sorry

theorem initial_state_identifiable (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) {T : ℝ} (hT : 0 ≤ T) {x z : S}
    (heq : ∀ y, P.p T x y = P.p T z y) : x = z := by
  sorry

theorem distinct_initial_states_separated (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) {T : ℝ} (hT : 0 ≤ T) {x z : S} (hxz : x ≠ z) :
    ∃ y, P.p T x y ≠ P.p T z y := by
  sorry

theorem finite_observation_separation (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) {T : ℝ} (hT : 0 ≤ T) (K : Finset S) :
    ∃ F : Finset S, ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
      ∃ y ∈ F, P.p T x y ≠ P.p T z y := by
  sorry

end BlockIndelChallenge
