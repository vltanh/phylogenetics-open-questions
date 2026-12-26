import CollisionRegularization.Main

namespace CollisionRegularizationChallenge

open scoped BigOperators
open Finset
variable {A B : Type*} [finA : Fintype A] [finB : Fintype B]

open CollisionRegularization

theorem push_isLaw (p : A → ℝ) (K : A → B → ℝ)
    (hp : IsLaw p) (hK : IsKernel K) : IsLaw (push K p) := by
  apply CollisionRegularization.push_isLaw <;> assumption

theorem channel_contraction (p q : A → ℝ) (K : A → B → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hK : IsKernel K) :
    h2 (push K p) (push K q) ≤ h2 p q := by
  apply CollisionRegularization.channel_contraction <;> assumption

theorem mixture_contraction (p : A → ℝ) (K J : A → B → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hK : ∀ a b, 0 ≤ K a b) (hJ : ∀ a b, 0 ≤ J a b) :
    h2 (push K p) (push J p) ≤ ∑ a, p a * h2 (K a) (J a) := by
  apply CollisionRegularization.mixture_contraction <;> assumption

theorem noise_isKernel (n : ℕ) (s : ℝ) : IsKernel (noiseKernel n s) := by
  apply CollisionRegularization.noise_isKernel <;> assumption

theorem noise_h2_exact (n : ℕ) (s t : ℝ) (hs : Angle s) (ht : Angle t)
    (x : Character n) :
    h2 (noiseKernel n s x) (noiseKernel n t x) =
      2 - 2 * Real.cos (s - t) ^ n := by
  apply CollisionRegularization.noise_h2_exact <;> assumption

theorem regularize_angle_bound (n : ℕ) (s t : ℝ) (hs : Angle s) (ht : Angle t)
    (p : Character n → ℝ) (hp : IsLaw p) :
    hellinger (regularize n s p) (regularize n t p) ≤
      Real.sqrt n * |s - t| := by
  apply CollisionRegularization.regularize_angle_bound <;> assumption

theorem regularize_zero (n : ℕ) (p : Character n → ℝ) : regularize n 0 p = p := by
  apply CollisionRegularization.regularize_zero <;> assumption

theorem regularize_contraction (n : ℕ) (s : ℝ) (p q : Character n → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    hellinger (regularize n s p) (regularize n s q) ≤ hellinger p q := by
  apply CollisionRegularization.regularize_contraction <;> assumption

theorem regularize_floor (n : ℕ) (s : ℝ) (hs : Angle s)
    (p : Character n → ℝ) (hp : IsLaw p) (y : Character n) :
    (Real.sin s ^ 2) ^ n ≤ regularize n s p y := by
  apply CollisionRegularization.regularize_floor <;> assumption

theorem regularize_positive (n : ℕ) (s : ℝ) (hs : Angle s) (hs0 : 0 < s)
    (p : Character n → ℝ) (hp : IsLaw p) (y : Character n) :
    0 < regularize n s p y := by
  apply CollisionRegularization.regularize_positive <;> assumption

theorem regularize_leafLaw (n : ℕ) (s : ℝ) (u : Fin n → ℝ)
    (core : Character n → ℝ) :
    regularize n s (leafLaw n u core) =
      leafLaw n (fun i => composeRate (u i) (Real.sin s ^ 2)) core := by
  apply CollisionRegularization.regularize_leafLaw <;> assumption

theorem regularize_rates_valid (n : ℕ) (s : ℝ) (hs : Angle s)
    (u : Fin n → ℝ) (hu : ValidRates n u) :
    ValidRates n (fun i => composeRate (u i) (Real.sin s ^ 2)) := by
  apply CollisionRegularization.regularize_rates_valid <;> assumption

theorem regularize_preserves_leafModel (n : ℕ) (s : ℝ) (hs : Angle s)
    (C : Set (Character n → ℝ)) (p : Character n → ℝ) (hp : LeafModel n C p) :
    LeafModel n C (regularize n s p) := by
  apply CollisionRegularization.regularize_preserves_leafModel <;> assumption

theorem regularize_path_certificate (n : ℕ) (s L : ℝ) (hs : Angle s)
    (γ : ℝ → Character n → ℝ)
    (hγ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsLaw (γ t))
    (hL : Budget γ L) :
    ThreePieceCertificate n (γ 0) (γ 1)
      (leftBridge n s (γ 0)) (middlePath n s γ) (rightBridge n s (γ 1))
      (Real.sqrt n * s) L (Real.sqrt n * s) := by
  apply CollisionRegularization.regularize_path_certificate <;> assumption

theorem certificate_total (n : ℕ) (s L : ℝ) :
    (Real.sqrt n * s) + L + (Real.sqrt n * s) = L + 2 * Real.sqrt n * s := by
  apply CollisionRegularization.certificate_total <;> assumption

theorem middle_probability_floor (n : ℕ) (s : ℝ) (hs : Angle s)
    (γ : ℝ → Character n → ℝ)
    (hγ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsLaw (γ t))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : Character n) :
    (Real.sin s ^ 2) ^ n ≤ middlePath n s γ t y := by
  apply CollisionRegularization.middle_probability_floor <;> assumption

theorem bridge_positive (n : ℕ) (s : ℝ) (hs : Angle s) (hs0 : 0 < s)
    (p : Character n → ℝ) (hp : IsLaw p) (hp0 : ∀ y, 0 < p y)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : Character n) :
    0 < leftBridge n s p t y := by
  apply CollisionRegularization.bridge_positive <;> assumption

theorem reverse_bridge_positive (n : ℕ) (s : ℝ) (hs : Angle s) (hs0 : 0 < s)
    (p : Character n → ℝ) (hp : IsLaw p) (hp0 : ∀ y, 0 < p y)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : Character n) :
    0 < rightBridge n s p t y := by
  apply CollisionRegularization.reverse_bridge_positive <;> assumption

theorem middle_continuous (n : ℕ) (s : ℝ) (γ : ℝ → Character n → ℝ)
    (hγ : ∀ y, Continuous (fun t => γ t y)) (y : Character n) :
    Continuous (fun t => middlePath n s γ t y) := by
  apply CollisionRegularization.middle_continuous <;> assumption

theorem left_continuous (n : ℕ) (s : ℝ) (p : Character n → ℝ)
    (y : Character n) : Continuous (fun t => leftBridge n s p t y) := by
  apply CollisionRegularization.left_continuous <;> assumption

theorem right_continuous (n : ℕ) (s : ℝ) (p : Character n → ℝ)
    (y : Character n) : Continuous (fun t => rightBridge n s p t y) := by
  apply CollisionRegularization.right_continuous <;> assumption

theorem certificate_error (n : ℕ) (s ε : ℝ) (hs : Angle s)
    (hε : 2 * Real.sqrt n * s ≤ ε) (L : ℝ) :
    (Real.sqrt n * s) + L + (Real.sqrt n * s) ≤ L + ε := by
  apply CollisionRegularization.certificate_error <;> assumption

theorem three_pieces_preserve_model (n : ℕ) (s : ℝ) (hs : Angle s)
    (C : Set (Character n → ℝ)) (γ : ℝ → Character n → ℝ)
    (hγ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → LeafModel n C (γ t))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    LeafModel n C (leftBridge n s (γ 0) t) ∧
    LeafModel n C (middlePath n s γ t) ∧
    LeafModel n C (rightBridge n s (γ 1) t) := by
  apply CollisionRegularization.three_pieces_preserve_model <;> assumption

end CollisionRegularizationChallenge
