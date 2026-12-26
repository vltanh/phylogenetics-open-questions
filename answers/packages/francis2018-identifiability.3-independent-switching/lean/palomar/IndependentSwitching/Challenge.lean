import Mathlib

/-! Independent statements. Deliberate proof holes are confined to this file. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators
open Matrix Kronecker

namespace IndependentSwitching

/-- A finite, symmetric, stationary hidden Markov model, with uniform initial law.
The emission distribution belongs to the state at the current site. -/
structure Model (S A : Type*) [Fintype S] [Fintype A] where
  transition : Matrix S S ℝ
  emission : S → A → ℝ
  transition_nonneg : ∀ i j, 0 ≤ transition i j
  transition_sum : ∀ i, ∑ j, transition i j = 1
  transition_symm : transition.transpose = transition
  emission_nonneg : ∀ i a, 0 ≤ emission i a
  emission_sum : ∀ i, ∑ a, emission i a = 1

/-- Reciprocal of the number of hidden states. States are assumed nonempty in theorems. -/
def uniformWeight (S : Type*) [Fintype S] : ℝ := (Fintype.card S : ℝ)⁻¹

/-- Conditional probability of a word, with its first emission at the specified hidden state. -/
def wordVector {S A : Type*} [Fintype S] [Fintype A] (M : Model S A) :
    List A → S → ℝ
  | [] => 1
  | a :: w => fun i => M.emission i a * (M.transition *ᵥ wordVector M w) i

/-- The ordinary HMM probability of a finite observed word. -/
def wordProbability {S A : Type*} [Fintype S] [Fintype A]
    (M : Model S A) (w : List A) : ℝ :=
  uniformWeight S * ∑ i, wordVector M w i

/-- Future-word probabilities after one hidden transition. -/
def feature {S A : Type*} [Fintype S] [Fintype A]
    (M : Model S A) (w : List A) : S → ℝ :=
  M.transition *ᵥ wordVector M w

/-- Nonsingularity is a checkable property of the transition matrix, not an identifiability axiom. -/
def Nonsingular {S A : Type*} [Fintype S] [Fintype A] (M : Model S A) : Prop :=
  Function.Injective M.transition.mulVec

/-- The individual state distributions are pairwise distinct; linear independence is not required. -/
def Separated {S A : Type*} [Fintype S] [Fintype A] (M : Model S A) : Prop :=
  Function.Injective M.emission

/-- Equality of the population distributions of all finite alignments. -/
def SameWordLaw {S T A : Type*} [Fintype S] [Fintype T] [Fintype A]
    (M : Model S A) (N : Model T A) : Prop :=
  ∀ w, wordProbability M w = wordProbability N w

/-- Diagonal action by an emission coordinate. -/
def diagonalMap {S A : Type*} [Fintype S] [DecidableEq S]
    (E : S → A → ℝ) (a : A) : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  (Matrix.diagonal fun i => E i a).mulVecLin

/-- One observation followed by a hidden transition, acting on future likelihoods. -/
def observationMap {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (M : Model S A) (a : A) : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  (diagonalMap M.emission a).comp M.transition.mulVecLin

/-- Weighted Euclidean pairing on the hidden-state coordinate space. -/
def gramForm {S : Type*} [Fintype S] (c : ℝ) :
    (S → ℝ) →ₗ[ℝ] (S → ℝ) →ₗ[ℝ] ℝ :=
  c • dotProductBilin ℝ ℝ

/-- Observable central-symbol forms. -/
def symbolForm {S A : Type*} [Fintype S] [DecidableEq S]
    (c : ℝ) (E : S → A → ℝ) (a : A) :
    (S → ℝ) →ₗ[ℝ] (S → ℝ) →ₗ[ℝ] ℝ :=
  (gramForm c).comp (diagonalMap E a)

/-- Observable form with two unobserved central sites. -/
def transitionForm {S : Type*} [Fintype S] (c : ℝ) (P : Matrix S S ℝ) :
    (S → ℝ) →ₗ[ℝ] (S → ℝ) →ₗ[ℝ] ℝ :=
  (gramForm c).comp P.mulVecLin

/-- Bits with an explicit product decomposition, for recursive independent switching kernels. -/
def Bits : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Bits n

instance bitsFintype (n : ℕ) : Fintype (Bits n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI : Fintype (Bits n) := ih
    exact inferInstanceAs (Fintype (Bool × Bits n))

instance bitsDecidableEq (n : ℕ) : DecidableEq (Bits n) := Classical.decEq _

def zeroBits : (n : ℕ) → Bits n
  | 0 => ()
  | n + 1 => (false, zeroBits n)

instance bitsNonempty (n : ℕ) : Nonempty (Bits n) := ⟨zeroBits n⟩

/-- Symmetric parent-switching probability at one reticulation. -/
def bitKernel (p : ℝ) : Matrix Bool Bool ℝ :=
  fun b c => if b = c then 1 - p else p

/-- Algebraic inverse, defined away from the singular value p=1/2. -/
def inverseBitKernel (p : ℝ) : Matrix Bool Bool ℝ :=
  fun b c => if b = c then (1 - p) / (1 - 2*p) else -p / (1 - 2*p)

/-- One independent switch per coordinate, at arbitrary coordinate-specific rates. -/
def switchingKernel : (ps : List ℝ) → Matrix (Bits ps.length) (Bits ps.length) ℝ
  | [] => 1
  | p :: ps => bitKernel p ⊗ₖ switchingKernel ps

def inverseSwitchingKernel : (ps : List ℝ) → Matrix (Bits ps.length) (Bits ps.length) ℝ
  | [] => 1
  | p :: ps => inverseBitKernel p ⊗ₖ inverseSwitchingKernel ps

/-- Rates defining a stochastic switching chain, including frozen and deterministic flips. -/
def AdmissibleRates (ps : List ℝ) : Prop := ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1

/-- The exact transition-rank obstruction. -/
def NoFairRates (ps : List ℝ) : Prop := ∀ p ∈ ps, p ≠ (1:ℝ)/2

/-- Averaging over hidden coordinates that are resampled independently at every site. -/
def averageFast {S F : Type*} [Fintype F] (v : S × F → ℝ) : S → ℝ :=
  fun s => uniformWeight F * ∑ f, v (s,f)

/-- A binary emission with success probability a at false and b at true. -/
def binaryEmission (a b : ℝ) (s y : Bool) : ℝ :=
  if y then (if s then b else a) else (1 - if s then b else a)

/-- Actual two-state, two-symbol HMM used for the explicit singular fibres. -/
def binaryModel (p a b : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    Model Bool Bool where
  transition := bitKernel p
  emission := binaryEmission a b
  transition_nonneg := by
    intro i j
    unfold bitKernel
    split_ifs <;> linarith [hp.1, hp.2]
  transition_sum := by
    intro i
    cases i <;> simp [bitKernel, Fintype.sum_bool] <;> ring
  transition_symm := by
    ext i j
    simp [bitKernel, eq_comm]
  emission_nonneg := by
    intro i j
    cases i <;> cases j <;> simp [binaryEmission] <;> linarith [ha.1, ha.2, hb.1, hb.2]
  emission_sum := by
    intro i
    cases i <;> simp [binaryEmission, Fintype.sum_bool] <;> ring

def fairExample₁ : Model Bool Bool :=
  binaryModel (1/2) (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)

def fairExample₂ : Model Bool Bool :=
  binaryModel (1/2) (1/3) (2/3) (by norm_num) (by norm_num) (by norm_num)

end IndependentSwitching
-- END SHARED DEFINITIONS

noncomputable section
open scoped BigOperators
open Matrix Kronecker
open IndependentSwitching
namespace IndependentSwitchingChallenge
variable {S T F A : Type*} [Fintype S] [Fintype T] [Fintype F]
  [DecidableEq S] [DecidableEq T]

theorem hmm_identifiable [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    ∃ e : S ≃ T,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, M.transition i j = N.transition (e i) (e j)) := by
  sorry

theorem state_count_identifiable [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    Fintype.card S = Fintype.card T := by
  sorry

theorem finite_word_witness [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N)
    (hne : ¬ ∃ e : S ≃ T,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, M.transition i j = N.transition (e i) (e j))) :
    ∃ w, wordProbability M w ≠ wordProbability N w := by
  sorry

theorem inverseSwitchingKernel_mul (ps : List ℝ) (hp : NoFairRates ps) :
    inverseSwitchingKernel ps * switchingKernel ps = 1 := by
  sorry

theorem switchingKernel_injective_iff (ps : List ℝ) :
    Function.Injective (switchingKernel ps).mulVec ↔ NoFairRates ps := by
  sorry

theorem independent_switching_identifiable {A : Type*} [Fintype A]
    (ps qs : List ℝ)
    (M : Model (Bits ps.length) A) (N : Model (Bits qs.length) A)
    (hM : M.transition = switchingKernel ps) (hN : N.transition = switchingKernel qs)
    (hp : NoFairRates ps) (hq : NoFairRates qs)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    ps.length = qs.length ∧ ∃ e : Bits ps.length ≃ Bits qs.length,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, switchingKernel ps i j = switchingKernel qs (e i) (e j)) := by
  sorry

theorem fresh_coordinate_lumping [Fintype A] [Nonempty F]
    (M : Model (S × F) A) (N : Model S A)
    (hP : ∀ s f t g, M.transition (s,f) (t,g) =
      N.transition s t * uniformWeight F)
    (hE : ∀ s a, N.emission s a = uniformWeight F * ∑ f, M.emission (s,f) a) :
    SameWordLaw M N := by
  sorry

theorem binary_fair_fibre (a b c d : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    SameWordLaw (binaryModel (1/2) a b (by norm_num) ha hb)
      (binaryModel (1/2) c d (by norm_num) hc hd) ↔ a + b = c + d := by
  sorry

theorem binary_fibre_interval (s a : ℝ) :
    (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ s-a ∧ s-a ≤ 1) ↔
      max 0 (s-1) ≤ a ∧ a ≤ min 1 s := by
  sorry

theorem fair_examples_same_word_law : SameWordLaw fairExample₁ fairExample₂ := by
  sorry

theorem fair_examples_separated : Separated fairExample₁ ∧ Separated fairExample₂ := by
  sorry

theorem fair_examples_not_emission_isomorphic :
    ¬ ∃ e : Bool ≃ Bool, ∀ i a, fairExample₁.emission i a = fairExample₂.emission (e i) a := by
  sorry

end IndependentSwitchingChallenge
