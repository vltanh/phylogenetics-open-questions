import Mathlib

set_option autoImplicit false

namespace PolytopeCalibrationChallenge

open scoped BigOperators

def IsMass {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def mass {X : Type*} [Fintype X] (p : X → ℝ)
    (event : X → Prop) : ℝ := by
  classical
  exact ∑ x, if event x then p x else 0

def Retains {X : Type*} (p q : X → ℝ) (δ : ℝ) (x : X) : Prop :=
  δ * q x ≤ p x

noncomputable def sampleMass {X : Type*} (p : X → ℝ) {n : ℕ} (y : Fin n → X) : ℝ :=
  ∏ i, p (y i)

noncomputable def affinity {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x, Real.sqrt (p x * q x)

structure PositiveBox (d : ℕ) where
  lower : Fin d → ℝ
  upper : Fin d → ℝ
  lowerPositive : ∀ j, 0 < lower j
  ordered : ∀ j, lower j ≤ upper j

def PositiveBox.inside {d : ℕ} (b : PositiveBox d) (x : Fin d → ℝ) : Prop :=
  ∀ j, b.lower j ≤ x j ∧ x j ≤ b.upper j

def PositiveBox.corner {d : ℕ} (b : PositiveBox d) (x : Fin d → ℝ) : Prop :=
  ∀ j, x j = b.lower j ∨ x j = b.upper j

noncomputable def pathWeight {H : Type*} {d : ℕ}
    (c : H → ℝ) (counts : H → Fin d → ℕ) (x : Fin d → ℝ) (h : H) : ℝ :=
  c h * ∏ j, (x j) ^ (counts h j)

def Wins {H : Type*} [LinearOrder H] (w : H → ℝ) (h : H) : Prop :=
  (∀ g, w g ≤ w h) ∧ ∀ g, g < h → w g < w h

noncomputable def falseFraction {E H : Type*} (report : Finset E)
    (matches : H → E → Bool) (h : H) : ℝ :=
  (report.sum fun e => if matches h e then (0 : ℝ) else 1) / (report.card : ℝ)

noncomputable def regenerativeWeight {k : ℕ} (p : ℝ) (h : Fin k → Bool) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ k *
    ∏ j, if h j then p else 1 - p


open scoped BigOperators
open Classical

noncomputable section

theorem evaluationCoverage {X : Type*} [Fintype X] (p q : X → ℝ) (δ : ℝ)
    (hp : IsMass p) (hq : IsMass q) (hδ : 0 < δ) (hδOne : δ < 1) :
    mass p (fun y => ¬ Retains p q δ y) ≤ δ := by
  sorry

theorem reportCoverage {X A E : Type*} [Fintype X]
    (p q : X → ℝ) (δ : ℝ) (decoder : X → Option A) (truth : A)
    (posterior : E → ℝ) (lower upper : X → E → ℝ)
    (hp : IsMass p) (hq : IsMass q) (hδ : 0 < δ) (hδOne : δ < 1)
    (hReport : ∀ y, Retains p q δ y →
      (∀ a, decoder y = some a → a = truth) ∧
      (∀ e, lower y e ≤ posterior e ∧ posterior e ≤ upper y e)) :
    mass p (fun y => (∃ a, decoder y = some a ∧ a ≠ truth) ∨
      ∃ e, posterior e < lower y e ∨ upper y e < posterior e) ≤ δ := by
  sorry

theorem affinityExclusion {X : Type*} [Fintype X] (n : ℕ)
    (p alt : X → ℝ) (q : (Fin n → X) → ℝ) (δ π : ℝ)
    (hp : IsMass p) (ha : IsMass alt) (hδ : 0 < δ) (hπ : 0 < π)
    (hMixture : ∀ y, π * sampleMass p y ≤ q y) :
    mass (sampleMass (n := n) p) (Retains (sampleMass alt) q δ) ≤
      (Real.sqrt (δ * π))⁻¹ * (affinity p alt) ^ n := by
  sorry

theorem cornerWinner {H : Type*} [LinearOrder H] {d : ℕ}
    (b : PositiveBox d) (c : H → ℝ) (counts : H → Fin d → ℕ) (h : H)
    (hPos : ∀ g, 0 < c g)
    (hCorners : ∀ x, b.corner x → Wins (pathWeight c counts x) h) :
    ∀ x, b.inside x → Wins (pathWeight c counts x) h := by
  sorry

theorem posteriorInterval (aLo a aHi bLo b bHi : ℝ)
    (haNonneg : 0 ≤ aLo) (hbNonneg : 0 ≤ bLo) (hPos : 0 < aLo + bLo)
    (ha : aLo ≤ a ∧ a ≤ aHi) (hb : bLo ≤ b ∧ b ≤ bHi) :
    aLo / (aLo + bHi) ≤ a / (a + b) ∧ a / (a + b) ≤ aHi / (aHi + bLo) := by
  sorry

theorem falseFractionBound {X H E : Type*} [Fintype X] [Fintype H]
    (p : X → ℝ) (latent : H → ℝ) (covered : X → Prop) (reports : X → Finset E)
    (matches : H → E → Bool) (α δ : ℝ)
    (hp : IsMass p) (hl : IsMass latent)
    (ha : 0 ≤ α ∧ α ≤ 1) (hd : 0 ≤ δ ∧ δ ≤ 1)
    (hCoverage : mass p (fun y => ¬ covered y) ≤ δ)
    (hLower : ∀ y, covered y → ∀ e ∈ reports y,
      1 - α ≤ mass latent (fun h => matches h e = true)) :
    (∑ y, p y * (∑ h, latent h * falseFraction (reports y) matches h)) ≤
      α + (1 - α) * δ := by
  sorry

theorem regenerativeLaw (k : ℕ) (p : ℝ) (hp : 0 < p ∧ p < 1) :
    (∑ h : Fin k → Bool, regenerativeWeight p h) =
      (1 / 2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ k := by
  sorry

theorem regenerativeDecoders (k : ℕ) (hk : 0 < k) :
    (∀ h : Fin k → Bool, h ≠ (fun _ => false) →
       regenerativeWeight (1 / 8) h < regenerativeWeight (k := k) (1 / 8) (fun _ => false)) ∧
    (∀ h : Fin k → Bool, h ≠ (fun _ => true) →
       regenerativeWeight (7 / 8) h < regenerativeWeight (k := k) (7 / 8) (fun _ => true)) ∧
    ∀ j : Fin k, ∀ p : ℝ, 0 < p → p < 1 →
      mass (regenerativeWeight p) (fun h => h j = true) /
        (∑ h : Fin k → Bool, regenerativeWeight p h) = p := by
  sorry

theorem abstentionBound {X H : Type*} [Fintype X] (p : X → ℝ)
    (report : X → Option H) (h₀ h₁ : H) (δ : ℝ) (hp : IsMass p) (hne : h₀ ≠ h₁)
    (h0 : mass p (fun y => report y ≠ none ∧ report y ≠ some h₀) ≤ δ)
    (h1 : mass p (fun y => report y ≠ none ∧ report y ≠ some h₁) ≤ δ) :
    1 - 2 * δ ≤ mass p (fun y => report y = none) := by
  sorry

end

end PolytopeCalibrationChallenge
