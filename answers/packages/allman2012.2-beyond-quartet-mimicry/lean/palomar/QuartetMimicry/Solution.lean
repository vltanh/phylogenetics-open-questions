module

public import QuartetMimicry.Results

noncomputable section
open scoped Classical

public section

namespace QuartetMimicryChallenge

open QuartetMimicry
open scoped BigOperators

variable {n : ℕ}

theorem stationary_attachment {I X A : Type*} [Fintype I]
    (π : A → ℝ) (weight : I → ℝ) (κ : I → A → X → ℝ) (target : A → X → ℝ)
    (hp : ∀ a, 0 < π a)
    (hLaw : ∀ a x, (∑ i, weight i * (π a * κ i a x)) = π a * target a x) :
    ∀ a x, (∑ i, weight i * κ i a x) = target a x := by
  exact QuartetMimicry.stationary_attachment π weight κ target hp hLaw

theorem independent_attachment {C I A : Type*} [Fintype C] [Fintype I] [Fintype A]
    (backbone : (C → A) → ℝ) (weight : C → I → ℝ)
    (kernel : C → I → A → ℝ) (target : C → A → ℝ)
    (hLaw : ∀ c a, (∑ i, weight c i * kernel c i a) = target c a) :
    (∑ classes : C → I, (∏ c, weight c (classes c)) *
      (∑ states : C → A, backbone states * ∏ c, kernel c (classes c) (states c))) =
      ∑ states : C → A, backbone states * ∏ c, target c (states c) := by
  exact QuartetMimicry.independent_attachment backbone weight kernel target hLaw

theorem rational_quartet_seed :
    PositiveMixture seedWeight seedPendant ∧
    (∀ i, 0 < seedInternal i ∧ seedInternal i < 1) ∧
    (∀ j, 0 < seedTargetPendant j ∧ seedTargetPendant j < 1) ∧
    (0 < seedTargetInternal ∧ seedTargetInternal < 1) ∧
    ∀ A, seedMixed A =
      signMoment seedTarget (fun _ => seedTargetInternal) seedTargetPendant A := by
  exact QuartetMimicry.rational_quartet_seed

theorem six_leaf_four_classes :
    Resolved joinedSource ∧ Resolved joinedTarget ∧
    (joinedSource \ joinedTarget).card = 2 ∧
    ∃ (weight : Fin 4 → ℝ) (x : Fin 4 → Fin 6 → ℝ)
      (internal : Fin 4 → LeafSet 6 → ℝ) (y : Fin 6 → ℝ) (target : LeafSet 6 → ℝ),
      PositiveMixture weight x ∧
        (∀ j A, A ∈ joinedSource → 0 < internal j A ∧ internal j A < 1) ∧
        (∀ i, 0 < y i ∧ y i < 1) ∧
        (∀ A ∈ joinedTarget, 0 < target A ∧ target A < 1) ∧
        ∀ A, (∑ j, weight j * signMoment joinedSource (internal j) (x j) A) =
          signMoment joinedTarget target y A := by
  exact QuartetMimicry.six_leaf_four_classes

theorem grid_moment_inverse (lo hi : Fin n → ℝ) (z : LeafSet n → ℝ)
    (hGrid : ∀ i, lo i < hi i) (A : LeafSet n) :
    (∑ J : LeafSet n, gridWeight lo hi z J * monomial (vertex lo hi J) A) = z A := by
  exact QuartetMimicry.grid_moment_inverse lo hi z hGrid A

theorem collapsed_skeleton_moment (p : ℝ) (R : Splits n) (A : LeafSet n) :
    internalMoment p R (fun _ => 1) A = centralMoment p A.card := by
  exact QuartetMimicry.collapsed_skeleton_moment p R A

theorem arbitrary_resolved_mimicry (p : ℝ) (hp : 0 < p ∧ p < 1) (hn : 4 ≤ n)
    (R S : Splits n) (hR : Resolved R) (hS : Resolved S) (anchor : Fin n)
    (center : Fin n → ℝ) (hCenter : ∀ i, 0 < center i ∧ center i < 1) :
    ∃ (u eps : ℝ), (0 < u ∧ u < 1) ∧ 0 < eps ∧
      ∀ (target : LeafSet n → ℝ) (y : Fin n → ℝ),
        (∀ A ∈ S, 0 < target A ∧ target A < 1 ∧ 1 - eps < target A) →
        (∀ i, 0 < y i ∧ y i < 1 ∧ |y i - center i| < eps) →
        ∃ (m : ℕ) (w : Fin m → ℝ) (x : Fin m → Fin n → ℝ),
          m ≤ (if p = 1 / 2 then 2 ^ (n - 1) else 2 ^ n - n) ∧
          PositiveMixture w x ∧
          (p = 1 / 2 → ∀ j, x j anchor = center anchor) ∧
          ∀ pattern,
            patternMass p (mixedMoment p R (fun _ => u) w x) pattern =
              patternMass p (siteMoment p S target y) pattern := by
  exact QuartetMimicry.arbitrary_resolved_mimicry p hp hn R S hR hS anchor center hCenter

end QuartetMimicryChallenge
