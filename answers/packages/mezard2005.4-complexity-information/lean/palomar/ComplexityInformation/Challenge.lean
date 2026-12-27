import Mathlib

open scoped Topology

set_option autoImplicit false

namespace ComplexityInformationChallenge

open scoped BigOperators

structure Broadcast (A : Type) [Fintype A] where
  prior : A → ℝ
  trans : A → A → ℝ
  prior_pos : ∀ x, 0 < prior x
  prior_sum : ∑ x : A, prior x = 1
  trans_nonneg : ∀ x y, 0 ≤ trans x y
  trans_sum : ∀ x, ∑ y : A, trans x y = 1
  reversible : ∀ x y, prior x * trans x y = prior y * trans y x

structure Signal (A B : Type) [Fintype B] where
  kernel : A → B → ℝ
  nonneg : ∀ x y, 0 ≤ kernel x y
  normalized : ∀ x, ∑ y : B, kernel x y = 1

structure Trial (A B : Type) [Fintype A] [Fintype B] (p : A → ℝ) where
  weight : B → ℝ
  belief : B → A → ℝ
  weight_nonneg : ∀ b, 0 ≤ weight b
  weight_sum : ∑ b : B, weight b = 1
  belief_nonneg : ∀ b x, 0 ≤ belief b x
  belief_sum : ∀ b, ∑ x : A, belief b x = 1
  consistent : ∀ x, ∑ b : B, weight b * belief b x = p x

noncomputable def canonicalSignal {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (T : Trial A B C.prior) : Signal A B where
  kernel x b := T.weight b * T.belief b x / C.prior x
  nonneg := by
    intro x b
    exact div_nonneg (mul_nonneg (T.weight_nonneg b) (T.belief_nonneg b x))
      (C.prior_pos x).le
  normalized := by
    intro x
    rw [← Finset.sum_div, T.consistent x, div_self (C.prior_pos x).ne']

noncomputable def signalMass {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) (b : B) : ℝ :=
  ∑ x : A, C.prior x * K.kernel x b

noncomputable def posterior {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) (b : B) (x : A) : ℝ :=
  C.prior x * K.kernel x b / signalMass C K b

noncomputable def edgeRatio {A : Type} [Fintype A] (C : Broadcast A)
    (η ζ : A → ℝ) : ℝ :=
  ∑ x : A, ∑ y : A, C.prior x * C.trans x y * (η x / C.prior x) * (ζ y / C.prior y)

noncomputable def starRatio {A : Type} [Fintype A] (C : Broadcast A)
    (j : ℕ) (η : Fin j → A → ℝ) : ℝ :=
  ∑ x : A, C.prior x * ∏ i : Fin j,
    ∑ y : A, C.trans x y * (η i y / C.prior y)

noncomputable def complexity {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) (d : ℕ) : ℝ :=
  ((d : ℝ) / 2) * (∑ b : B, ∑ c : B, signalMass C K b * signalMass C K c *
    (let r := edgeRatio C (posterior C K b) (posterior C K c); r * Real.log r)) -
  (∑ b : Fin d → B, (∏ i : Fin d, signalMass C K (b i)) *
    (let r := starRatio C d (fun i => posterior C K (b i)); r * Real.log r))

noncomputable def edgeSpins {A : Type} [Fintype A] (C : Broadcast A) (xy : A × A) : ℝ :=
  C.prior xy.1 * C.trans xy.1 xy.2

noncomputable def acrossEdge {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    (C : Broadcast A) (K : Signal A B) (J : Signal A D) (bc : B × D) : ℝ :=
  ∑ x : A, ∑ y : A, C.prior x * C.trans x y * K.kernel x bc.1 * J.kernel y bc.2

noncomputable def starKernel {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) {j : ℕ} (x : A) (b : Fin j → B) : ℝ :=
  ∏ i : Fin j, ∑ y : A, C.trans x y * K.kernel y (b i)

noncomputable def starSignalMass {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) {j : ℕ} (b : Fin j → B) : ℝ :=
  ∑ x : A, C.prior x * starKernel C K x b

noncomputable def entropy {A : Type} [Fintype A] (w : A → ℝ) : ℝ :=
  -∑ a : A, w a * Real.log (w a)

noncomputable def starTC {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) (j : ℕ) : ℝ :=
  j * entropy (signalMass C K) - entropy (starSignalMass (j := j) C K)

noncomputable def edgeInfo {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    (C : Broadcast A) (K : Signal A B) (J : Signal A D) : ℝ :=
  entropy (signalMass C K) + entropy (signalMass C J) - entropy (acrossEdge C K J)

noncomputable def vertexEntropy {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) (d : ℕ) : ℝ :=
  entropy (fun v : A × (Fin d → B) => C.prior v.1 * starKernel C K v.1 v.2) -
    entropy (starSignalMass (j := d) C K)

noncomputable def edgeEntropy {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) : ℝ :=
  entropy (fun v : (A × A) × (B × B) => edgeSpins C v.1 *
    K.kernel v.1.1 v.2.1 * K.kernel v.1.2 v.2.2) - entropy (acrossEdge C K K)

def fixedPoint {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) (k : ℕ) : Prop :=
  ∀ f : (A → ℝ) → ℝ,
    (∑ b : Fin k → B, starSignalMass C K b *
      f (fun x => C.prior x * starKernel C K x b / starSignalMass C K b)) =
    ∑ b : B, signalMass C K b * f (posterior C K b)

def Layer (A : Type) (k : ℕ) : ℕ → Type
  | 0 => A
  | n + 1 => Fin k → Layer A k n

instance layerFintype (A : Type) [Fintype A] (k n : ℕ) : Fintype (Layer A k n) := by
  induction n with
  | zero => exact ‹Fintype A›
  | succ n ih =>
      letI := ih
      change Fintype (Fin k → Layer A k n)
      infer_instance

noncomputable def layerKernel {A : Type} [Fintype A] (C : Broadcast A) (k : ℕ)
    (n : ℕ) : A → Layer A k n → ℝ :=
  match n with
  | 0 => fun x b => by classical exact if x = b then 1 else 0
  | m + 1 => fun x b => ∏ i : Fin k, ∑ y : A, C.trans x y * layerKernel C k m y (b i)

noncomputable def layerSignal {A : Type} [Fintype A]
    (C : Broadcast A) (k n : ℕ) : Signal A (Layer A k n) where
  kernel := layerKernel C k n
  nonneg := by
    sorry
  normalized := by
    sorry

noncomputable def layerEntropy {A : Type} [Fintype A]
    (C : Broadcast A) (k n : ℕ) : ℝ :=
  entropy (signalMass C (layerSignal C k n))


open scoped BigOperators
open Filter

theorem canonical_posterior {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (T : Trial A B C.prior) :
    (∀ b, signalMass C (canonicalSignal C T) b = T.weight b) ∧
      (∀ b x, 0 < T.weight b → posterior C (canonicalSignal C T) b x = T.belief b x) := by
  sorry

theorem information_balance {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) (d : ℕ) :
    complexity C K d = ((d : ℝ) / 2) * edgeInfo C K K - starTC C K d := by
  sorry

theorem exact_sphere_entropy {A : Type} [Fintype A]
    (C : Broadcast A) (k n : ℕ) (hk : 1 ≤ k) :
    complexity C (layerSignal C k n) (k + 1) =
      entropy (starSignalMass (j := k + 1) C (layerSignal C k n)) -
        ((k + 1 : ℝ) / 2) * entropy (acrossEdge C (layerSignal C k n) (layerSignal C k n)) := by
  sorry

theorem depth_refinement {A : Type} [Fintype A]
    (C : Broadcast A) (k n : ℕ) (hk : 1 ≤ k) :
    let B := layerSignal C k n
    let D := layerSignal C k (n + 1)
    let e := edgeInfo C B B
    let e' := edgeInfo C B D
    complexity C B (k + 1) =
      layerEntropy C k (n + 1) - k * layerEntropy C k n +
        (((k + 1 : ℝ) / 2) - 1) * e + (e - e') ∧
      0 ≤ e - e' ∧ e - e' ≤ e - edgeInfo C D D := by
  sorry

theorem boundary_entropy_correction {A : Type} [Fintype A]
    (C : Broadcast A) (k : ℕ) (hk : 2 ≤ k) :
    ∃ h c i s : ℝ,
      Tendsto (fun n => layerEntropy C k n - (k : ℝ)^n * h) atTop (𝓝 c) ∧
      Tendsto (fun n => edgeInfo C (layerSignal C k n) (layerSignal C k n)) atTop (𝓝 i) ∧
      Tendsto (fun n => complexity C (layerSignal C k n) (k + 1)) atTop (𝓝 s) ∧
      s = (k - 1 : ℝ) * (i / 2 - c) := by
  sorry

theorem fixed_point_bethe_balance {A B : Type} [Fintype A] [Fintype B]
    (C : Broadcast A) (K : Signal A B) (k : ℕ) (hk : 1 ≤ k)
    (hfix : fixedPoint C K k) :
    complexity C K (k + 1) =
      (((k + 1 : ℝ) / 2) * entropy (edgeSpins C) - k * entropy C.prior) -
      (((k + 1 : ℝ) / 2) * edgeEntropy C K - k * vertexEntropy C K (k + 1)) := by
  sorry

end ComplexityInformationChallenge
