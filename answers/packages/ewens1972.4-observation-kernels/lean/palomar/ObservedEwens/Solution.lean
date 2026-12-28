module
public import ObservedEwens.Mobility
public import ObservedEwens.Power

public noncomputable section

namespace ObservedEwensChallenge
open Polynomial ObservedEwens
open scoped BigOperators

variable {n : ℕ} {Y : Type*} [Fintype Y]

theorem normalizing_identity (n : ℕ) (t : ℝ) :
    (∑ b : Latent n, weight b * t ^ b.length) = normalizer n t := by
  exact ObservedEwens.normalizing_identity n t

theorem probability_law (A : Channel n Y) {t : ℝ} (ht : 0 < t) :
    (∀ y, 0 ≤ observed A t y) ∧ ∑ y, observed A t y = 1 := by
  exact ObservedEwens.probability_law A ht

theorem observed_formula (A : Channel n Y) (y : Y) (t : ℝ) :
    observed A t y = (numerator A y).eval t / normalizer n t := by
  exact ObservedEwens.observed_formula A y t

theorem coefficient_formula (A : Channel n Y) (y : Y) (k : ℕ) :
    (numerator A y).coeff k =
      ∑ b : Latent n, if b.length = k then weight b * A.readout b y else 0 := by
  exact ObservedEwens.coefficient_formula A y k

theorem coefficient_support (A : Channel n Y) (y : Y) {k : ℕ} (hk : n < k) :
    (numerator A y).coeff k = 0 := by
  exact ObservedEwens.coefficient_support A y hk

theorem ratio_iff (A : Channel n Y) {y v : Y} (hy : possible A y) (hv : possible A v) :
    (∀ t : ℝ, 0 < t → observed A t y / observed A t v = observed A 1 y / observed A 1 v) ↔
      profile A y = profile A v := by
  exact ObservedEwens.ratio_iff A hy hv

theorem sufficient_iff {Z : Type*} [DecidableEq Z] (A : Channel n Y) (s : Y → Z) :
    Sufficient A s ↔ ∀ y v, possible A y → possible A v → s y = s v →
      profile A y = profile A v := by
  exact ObservedEwens.sufficient_iff A s

theorem profile_sufficient (A : Channel n Y) : Sufficient A (profile A) := by
  exact ObservedEwens.profile_sufficient A

theorem exact_size_iff (A : Channel n Y) (cell : Finset Y) (r : Y → ℝ) (a : ℝ) :
    (∀ t : ℝ, 0 < t → ∑ y ∈ cell, r y * observed A t y =
      a * ∑ y ∈ cell, observed A t y) ↔
    ∀ k : ℕ, ∑ y ∈ cell, r y * (numerator A y).coeff k =
      a * ∑ y ∈ cell, (numerator A y).coeff k := by
  exact ObservedEwens.exact_size_iff A cell r a

theorem power_iff (A : Channel n Y) (q : Y → ℝ) (hq : ∑ y, q y = 1)
    {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) :
    (∃ r : Y → ℝ, (∀ y, 0 ≤ r y ∧ r y ≤ 1) ∧
      (∀ t : ℝ, 0 < t → ∑ y, r y * observed A t y = a) ∧ a < ∑ y, r y * q y) ↔
    q ∉ Submodule.span ℝ (Set.range (fun k : ℕ => fun y => (numerator A y).coeff k)) := by
  exact ObservedEwens.power_iff A q hq h₀ h₁

theorem perfect_profile {n : ℕ} (b v : Latent n) :
    profile (perfect n) b = profile (perfect n) v ↔ b.length = v.length := by
  exact ObservedEwens.perfect_profile b v

theorem fair_mass_law {n : ℕ} (b : Latent n) :
    (∀ y, 0 ≤ fairMass b y) ∧ ∑ y, fairMass b y = 1 := by
  exact ObservedEwens.fair_mass_law b

theorem observed_count_fails :
    let A : Channel 4 (Fin 5) := ⟨fairMass, fun b => (fair_mass_law b).1, fun b => (fair_mass_law b).2⟩
    observed A 1 1 / observed A 1 2 = 20 / 9 ∧ observed A 2 1 / observed A 2 2 = 2 := by
  exact ObservedEwens.observed_count_fails

theorem unknown_channel {n : ℕ} {Y : Type*} [Fintype Y] (p : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1) {t : ℝ} (ht : 0 < t) :
    observed (uninformative (n := n) p hp hs) t = p := by
  exact ObservedEwens.unknown_channel p hp hs ht

end ObservedEwensChallenge
