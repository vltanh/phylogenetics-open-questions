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
