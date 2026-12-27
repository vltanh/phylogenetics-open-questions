module

public import Mathlib

/-! The left and right copy assignments name private source slots and
one shared set. Every source slot named on a side is required to occur on
that side. Theorem 1 computes the matrix rank and the Gram polynomial,
which records the squares of the singular values with multiplicity.
Theorem 2 recovers groups of output copies from quartet margins
under independent invertible stochastic channels. -/

open scoped BigOperators

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace CopySpectrum

variable {k l r a b s : ℕ}

/-- A conditional matrix for each assignment of the shared source slots. -/
abbrev Slices (k a b s : ℕ) :=
  (Fin s → Fin k) → Matrix (Fin a → Fin k) (Fin b → Fin k) ℂ

/-- Fill a copied coordinate from its private or shared original coordinate. -/
def liftSlots {m z k s : ℕ} (f : Fin m → Fin z ⊕ Fin s)
    (privateValues : Fin z → Fin k) (sharedValues : Fin s → Fin k) : Fin m → Fin k :=
  fun i => (f i).elim privateValues sharedValues

/-- Flattening of the output across the cut with l left and r right slots.
The two maps encode the copy assignment on the two sides of the cut. -/
noncomputable def copiedFlattening (T : Slices k a b s)
    (left : Fin l → Fin a ⊕ Fin s) (right : Fin r → Fin b ⊕ Fin s) :
    Matrix (Fin l → Fin k) (Fin r → Fin k) ℂ :=
  fun row col => ∑ shared : Fin s → Fin k, ∑ privateLeft : Fin a → Fin k,
    ∑ privateRight : Fin b → Fin k,
      if row = liftSlots left privateLeft shared ∧ col = liftSlots right privateRight shared
      then T shared privateLeft privateRight else 0

noncomputable def probabilityEntropy {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

def ProbabilityVector {d : ℕ} (p : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def JointLaw {n k : ℕ} (p : (Fin n → Fin k) → ℝ) : Prop :=
  (∀ bits, 0 ≤ p bits) ∧ ∑ bits, p bits = 1

noncomputable def pairMarginal {n k : ℕ} (p : (Fin n → Fin k) → ℝ)
    (u v : Fin n) (x y : Fin k) : ℝ :=
  ∑ input : Fin n → Fin k, if input u = x ∧ input v = y then p input else 0

noncomputable def pairSupport {n k : ℕ} (p : (Fin n → Fin k) → ℝ) (u v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun cell : Fin k × Fin k =>
    0 < pairMarginal p u v cell.1 cell.2)).card

def TwoCopies {m n : ℕ} (f : Fin m → Fin n) : Prop :=
  ∀ i, ∃ u v, u ≠ v ∧ f u = i ∧ f v = i

def FourDistinct {m : ℕ} (u v w z : Fin m) : Prop :=
  u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z

def ValidChannels {m k : ℕ} (channel : Fin m → Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ u, (channel u).det ≠ 0 ∧
    (∀ out state, 0 ≤ channel u out state) ∧
    ∀ state, ∑ out, channel u out state = 1

noncomputable def quartetFlattening {m n k : ℕ} (p : (Fin n → Fin k) → ℝ)
    (f : Fin m → Fin n) (channel : Fin m → Matrix (Fin k) (Fin k) ℝ)
    (u v w z : Fin m) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ :=
  fun row col => ∑ input : Fin n → Fin k, p input *
    channel u row.1 (input (f u)) * channel v row.2 (input (f v)) *
    channel w col.1 (input (f w)) * channel z col.2 (input (f z))

def PassesQuartetTest {m n k : ℕ} (p : (Fin n → Fin k) → ℝ)
    (f : Fin m → Fin n) (channel : Fin m → Matrix (Fin k) (Fin k) ℝ) (u v : Fin m) : Prop :=
  ∀ w z, FourDistinct u v w z → (quartetFlattening p f channel u v w z).rank ≤ k

end CopySpectrum
-- END SHARED DEFINITIONS

namespace CopySpectrumChallenge

open CopySpectrum

/-- Theorem 1. Copied cut rank and squared Schmidt spectrum via its Gram characteristic polynomial. -/
theorem cut_spectrum {k l r a b s : ℕ} (nonemptyAlphabet : 0 < k)
    (T : Slices k a b s) (left : Fin l → Fin a ⊕ Fin s) (right : Fin r → Fin b ⊕ Fin s)
    (leftCovers : Function.Surjective left) (rightCovers : Function.Surjective right) :
    let M := copiedFlattening T left right
    M.rank = (∑ q : Fin s → Fin k, (T q).rank) ∧
    (M * Matrix.conjTranspose M).charpoly =
      Polynomial.X ^ (k ^ l - k ^ (s + a)) *
        ∏ q : Fin s → Fin k, (T q * Matrix.conjTranspose (T q)).charpoly := by
  sorry

/-- Theorem 1. Entropy of the concatenated, scaled block spectra. -/
theorem sector_entropy {sectors width : ℕ} (weight : Fin sectors → ℝ)
    (inside : Fin sectors → Fin width → ℝ)
    (hweight : ProbabilityVector weight) (hinside : ∀ q, ProbabilityVector (inside q)) :
    -(∑ q, ∑ j, (weight q * inside q j) * Real.log (weight q * inside q j)) =
      probabilityEntropy weight + ∑ q, weight q * probabilityEntropy (inside q) := by
  sorry

/-- Theorem 2. For one pair, the same-source bound or the exact largest distinct-source rank. -/
theorem quartet_ranks {m n k : ℕ} (alphabet : 2 ≤ k) (p : (Fin n → Fin k) → ℝ)
    (f : Fin m → Fin n) (channel : Fin m → Matrix (Fin k) (Fin k) ℝ)
    (hp : JointLaw p) (copies : TwoCopies f) (hchannel : ValidChannels channel)
    (u v : Fin m) (distinctPair : u ≠ v) :
    (f u = f v → PassesQuartetTest p f channel u v) ∧
    (f u ≠ f v →
      (∀ w z, FourDistinct u v w z →
        (quartetFlattening p f channel u v w z).rank ≤ pairSupport p (f u) (f v)) ∧
      ∃ w z, FourDistinct u v w z ∧
        (quartetFlattening p f channel u v w z).rank = pairSupport p (f u) (f v)) := by
  sorry

/-- Theorem 2. Exact success condition for recovering all copy groups. -/
theorem recover_copy_groups {m n k : ℕ} (alphabet : 2 ≤ k) (p : (Fin n → Fin k) → ℝ)
    (f : Fin m → Fin n) (channel : Fin m → Matrix (Fin k) (Fin k) ℝ)
    (hp : JointLaw p) (copies : TwoCopies f) (hchannel : ValidChannels channel) :
    (∀ u v, u ≠ v → (PassesQuartetTest p f channel u v ↔ f u = f v)) ↔
      ∀ i j, i ≠ j → k < pairSupport p i j := by
  sorry

end CopySpectrumChallenge
