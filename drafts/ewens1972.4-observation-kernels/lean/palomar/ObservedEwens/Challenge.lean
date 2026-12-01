module

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public noncomputable section
namespace ObservedEwens

open Polynomial
open scoped BigOperators

/-- One set partition per labelled sample configuration. The canonical ordering of
blocks is by largest sample index and conveys no additional data. -/
abbrev Latent (n : ℕ) := OrderedFinpartition n

/-- Multiplicity attached by the Ewens law to a particular labelled partition. -/
def weight {n : ℕ} (b : Latent n) : ℝ :=
  ∏ i, (Nat.factorial (b.partSize i - 1) : ℝ)

def normalizer (n : ℕ) (t : ℝ) : ℝ := ∏ i : Fin n, (t + i.val)

def law {n : ℕ} (t : ℝ) (b : Latent n) : ℝ :=
  weight b * t ^ b.length / normalizer n t

/-- The conditional observation probabilities for one finite experimental readout. -/
structure Channel (n : ℕ) (Y : Type*) [Fintype Y] where
  readout : Latent n → Y → ℝ
  nonneg : ∀ b y, 0 ≤ readout b y
  total : ∀ b, ∑ y, readout b y = 1

variable {n : ℕ} {Y : Type*} [Fintype Y]

def observed (A : Channel n Y) (t : ℝ) (y : Y) : ℝ :=
  ∑ b, law t b * A.readout b y

def numerator (A : Channel n Y) (y : Y) : ℝ[X] :=
  ∑ b, monomial b.length (weight b * A.readout b y)

def profile (A : Channel n Y) (y : Y) : ℝ[X] :=
  C (((numerator A y).eval 1)⁻¹) * numerator A y

def possible (A : Channel n Y) (y : Y) : Prop := ∃ b, 0 < A.readout b y

def fibre {Z : Type*} [DecidableEq Z] (s : Y → Z) (y : Y) : Finset Y :=
  Finset.univ.filter fun v => s v = s y

/-- An observable summary is sufficient if the conditional law of the readout in
each positive-mass fibre agrees with its law at reference concentration one. -/
def Sufficient {Z : Type*} [DecidableEq Z] (A : Channel n Y) (s : Y → Z) : Prop :=
  ∀ y, possible A y → ∀ t : ℝ, 0 < t →
    observed A t y / (∑ v ∈ fibre s y, observed A t v) =
    observed A 1 y / (∑ v ∈ fibre s y, observed A 1 v)

/-- Perfect resolution records the latent labelled partition itself. -/
def perfect (n : ℕ) : Channel n (Latent n) where
  readout b v := if b = v then 1 else 0
  nonneg _ _ := by split <;> norm_num
  total b := by simp

/-- A concentration-independent readout that can ignore the latent configuration. -/
def uninformative (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1) : Channel n Y :=
  ⟨fun _ => p, fun _ => hp, fun _ => hs⟩

/-- List, with multiplicity, of counts in the first mobility class for all binary
assignments of latent blocks. A block of size m is reported wholly in one class. -/
def binaryCounts : List ℕ → List ℕ
  | [] => [0]
  | m :: ms => binaryCounts ms ++ (binaryCounts ms).map (m + ·)

/-- Unnamed mobility classes give the smaller of the two reported counts. -/
def minor (n r : ℕ) : Fin (n+1) :=
  ⟨min r (n-r), Nat.lt_succ_of_le ((min_le_right _ _).trans (Nat.sub_le _ _))⟩

def reports {n : ℕ} (b : Latent n) : List (Fin (n+1)) :=
  (binaryCounts (List.ofFn b.partSize)).map (minor n)

/-- Channel that independently assigns each latent allele one of two equiprobable
apparent mobility classes and pools all sample copies with that mobility. -/
def fairMass {n : ℕ} (b : Latent n) (y : Fin (n+1)) : ℝ :=
  ((reports b).count y : ℝ) / (2 ^ b.length)

end ObservedEwens

namespace ObservedEwensChallenge
open Polynomial ObservedEwens
open scoped BigOperators

variable {n : ℕ} {Y : Type*} [Fintype Y]

theorem normalizing_identity (n : ℕ) (t : ℝ) :
    (∑ b : Latent n, weight b * t ^ b.length) = normalizer n t := by
  sorry

theorem probability_law (A : Channel n Y) {t : ℝ} (ht : 0 < t) :
    (∀ y, 0 ≤ observed A t y) ∧ ∑ y, observed A t y = 1 := by
  sorry

theorem observed_formula (A : Channel n Y) (y : Y) (t : ℝ) :
    observed A t y = (numerator A y).eval t / normalizer n t := by
  sorry

theorem coefficient_formula (A : Channel n Y) (y : Y) (k : ℕ) :
    (numerator A y).coeff k =
      ∑ b : Latent n, if b.length = k then weight b * A.readout b y else 0 := by
  sorry

theorem coefficient_support (A : Channel n Y) (y : Y) {k : ℕ} (hk : n < k) :
    (numerator A y).coeff k = 0 := by
  sorry

theorem ratio_iff (A : Channel n Y) {y v : Y} (hy : possible A y) (hv : possible A v) :
    (∀ t : ℝ, 0 < t → observed A t y / observed A t v = observed A 1 y / observed A 1 v) ↔
      profile A y = profile A v := by
  sorry

theorem sufficient_iff {Z : Type*} [DecidableEq Z] (A : Channel n Y) (s : Y → Z) :
    Sufficient A s ↔ ∀ y v, possible A y → possible A v → s y = s v →
      profile A y = profile A v := by
  sorry

theorem profile_sufficient (A : Channel n Y) : Sufficient A (profile A) := by
  sorry

theorem exact_size_iff (A : Channel n Y) (cell : Finset Y) (r : Y → ℝ) (a : ℝ) :
    (∀ t : ℝ, 0 < t → ∑ y ∈ cell, r y * observed A t y =
      a * ∑ y ∈ cell, observed A t y) ↔
    ∀ k : ℕ, ∑ y ∈ cell, r y * (numerator A y).coeff k =
      a * ∑ y ∈ cell, (numerator A y).coeff k := by
  sorry

theorem power_iff (A : Channel n Y) (q : Y → ℝ) (hq : ∑ y, q y = 1)
    {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) :
    (∃ r : Y → ℝ, (∀ y, 0 ≤ r y ∧ r y ≤ 1) ∧
      (∀ t : ℝ, 0 < t → ∑ y, r y * observed A t y = a) ∧ a < ∑ y, r y * q y) ↔
    q ∉ Submodule.span ℝ (Set.range (fun k : ℕ => fun y => (numerator A y).coeff k)) := by
  sorry

theorem perfect_profile {n : ℕ} (b v : Latent n) :
    profile (perfect n) b = profile (perfect n) v ↔ b.length = v.length := by
  sorry

theorem fair_mass_law {n : ℕ} (b : Latent n) :
    (∀ y, 0 ≤ fairMass b y) ∧ ∑ y, fairMass b y = 1 := by
  sorry

theorem observed_count_fails :
    let A : Channel 4 (Fin 5) := ⟨fairMass, fun b => (fair_mass_law b).1, fun b => (fair_mass_law b).2⟩
    observed A 1 1 / observed A 1 2 = 20 / 9 ∧ observed A 2 1 / observed A 2 2 = 2 := by
  sorry

theorem unknown_channel {n : ℕ} {Y : Type*} [Fintype Y] (p : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1) {t : ℝ} (ht : 0 < t) :
    observed (uninformative (n := n) p hp hs) t = p := by
  sorry

end ObservedEwensChallenge
