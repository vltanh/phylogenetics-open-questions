import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SimpRw

noncomputable section

namespace SVDSeparation
open scoped BigOperators

abbrev State := Fin 4
abbrev Pair := State × State
abbrev Pattern := State × State × State × State
abbrev Tensor := Pattern → ℝ

def sign (i : State) : ℝ := ![1, 1, -1, -1] i
def weight (x : Pattern) : ℝ := sign x.1 * sign x.2.1
def mass (p : Tensor) : ℝ := ∑ x, p x
def Probability (p : Tensor) : Prop := (∀ x, 0 ≤ p x) ∧ mass p = 1
def FullSupport (p : Tensor) : Prop := ∀ x, 0 < p x
def contrast (p : Tensor) : ℝ := ∑ x, weight x * p x
def tv (p q : Tensor) : ℝ := (∑ x, |p x - q x|) / 2
def nonnegativeContrast (p : Tensor) : Prop := 0 ≤ contrast p
def uniform : Tensor := fun _ => 1 / 256
def obstruction (a : ℝ) : Tensor := fun x => (1 - a * weight x) / 256

def flat0 (p : Tensor) : Matrix Pair Pair ℝ := fun ij kl => p (ij.1, ij.2, kl.1, kl.2)
def flat1 (p : Tensor) : Matrix Pair Pair ℝ := fun ik jl => p (ik.1, jl.1, ik.2, jl.2)
def flat2 (p : Tensor) : Matrix Pair Pair ℝ := fun il jk => p (il.1, jk.1, jk.2, il.2)

def marginal0 (p : Tensor) (i : State) : ℝ := ∑ j, ∑ k, ∑ l, p (i,j,k,l)
def marginal1 (p : Tensor) (j : State) : ℝ := ∑ i, ∑ k, ∑ l, p (i,j,k,l)
def marginal2 (p : Tensor) (k : State) : ℝ := ∑ i, ∑ j, ∑ l, p (i,j,k,l)
def marginal3 (p : Tensor) (l : State) : ℝ := ∑ i, ∑ j, ∑ k, p (i,j,k,l)

/-- Recode only the first taxon's alphabet. -/
def recode (e : Equiv.Perm State) (p : Tensor) : Tensor := fun x => p (e x.1,x.2)
def liftFirst (e : Equiv.Perm State) : Equiv.Perm Pair := e.prodCongr (Equiv.refl State)
def liftPattern (e : Equiv.Perm State) : Equiv.Perm Pattern :=
  e.prodCongr (Equiv.refl (State × State × State))

def flip : Equiv.Perm State := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

/-- Squared Frobenius distance, without a square-root convention. -/
def frobSq {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, (A i j - B i j)^2

/-- All squared distances achieved by matrices of rank at most r. -/
def rankDistances {m n : Type*} [Fintype m] [Fintype n]
    (r : ℕ) (A : Matrix m n ℝ) : Set ℝ :=
  {d | ∃ B : Matrix m n ℝ, B.rank ≤ r ∧ frobSq A B = d}

def empirical {n : ℕ} (data : Fin n → Pattern) : Tensor :=
  fun x => (∑ t, if data t = x then (1 : ℝ) else 0) / n

/-- The pair matrix at the first two leaves. -/
def pairMatrix (p : Tensor) : Matrix State State ℝ :=
  fun i j => ∑ k, ∑ l, p (i,j,k,l)

/-- A mixture of identical conditional kernels for a pair, including clock models. -/
def PairGram (p : Tensor) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (v : Fin n → State → ℝ),
    (∀ h, 0 ≤ w h) ∧ ∀ i j, pairMatrix p i j = ∑ h, w h * v h i * v h j

def spectralSummary (p : Tensor) (r : ℕ) : Set ℝ × Set ℝ × Set ℝ :=
  (rankDistances r (flat0 p), rankDistances r (flat1 p), rankDistances r (flat2 p))

/-- Four-state Jukes--Cantor transition with retention parameter b. -/
def jc (b : ℝ) (i j : State) : ℝ := (if i = j then b else 0) + (1-b)/4

/-- A four-leaf clock star with a uniform ancestral state. -/
def jcStar (b : ℝ) : Tensor := fun x =>
  ∑ r : State, (1/4:ℝ) * jc b r x.1 * jc b r x.2.1 *
    jc b r x.2.2.1 * jc b r x.2.2.2

end SVDSeparation

namespace SVDSeparationChallenge
open SVDSeparation

-- Statement-only obligations; Solution has no placeholders.
theorem contrast_lipschitz (p q : Tensor) : |contrast p - contrast q| ≤ 2 * tv p q := by
  sorry

theorem pairGram_nonnegative {p : Tensor} (hp : PairGram p) : nonnegativeContrast p := by
  sorry

theorem negative_contrast_distance {p q : Tensor} {a : ℝ}
    (hp : contrast p = -a) (hq : nonnegativeContrast q) : a / 2 ≤ tv p q := by
  sorry

theorem recode_rankDistances (e : Equiv.Perm State) (p : Tensor) (r : ℕ) :
    rankDistances r (flat0 (recode e p)) = rankDistances r (flat0 p) ∧
    rankDistances r (flat1 (recode e p)) = rankDistances r (flat1 p) ∧
    rankDistances r (flat2 (recode e p)) = rankDistances r (flat2 p) := by
  sorry

theorem recode_ranks (e : Equiv.Perm State) (p : Tensor) :
    (flat0 (recode e p)).rank = (flat0 p).rank ∧
    (flat1 (recode e p)).rank = (flat1 p).rank ∧
    (flat2 (recode e p)).rank = (flat2 p).rank := by
  sorry

theorem flip_contrast (p : Tensor) : contrast (recode flip p) = -contrast p := by
  sorry

theorem spectral_collision_distance (p q : Tensor) (hq : nonnegativeContrast q) :
    contrast p / 2 ≤ tv (recode flip p) q := by
  sorry

theorem empirical_recode (e : Equiv.Perm State) {n : ℕ} (data : Fin n → Pattern) :
    empirical (fun t => liftPattern e.symm (data t)) = recode e (empirical data) := by
  sorry

theorem empirical_procedure_invariant {O : Type*}
    (procedure : (ℕ → Set ℝ × Set ℝ × Set ℝ) → O)
    (e : Equiv.Perm State) {n : ℕ} (data : Fin n → Pattern) :
    procedure (spectralSummary (empirical (fun t => liftPattern e.symm (data t)))) =
      procedure (spectralSummary (empirical data)) := by
  sorry

theorem jcStar_pairGram (b : ℝ) : PairGram (jcStar b) := by
  sorry

theorem jcStar_contrast (b : ℝ) : contrast (jcStar b) = b^2 := by
  sorry

theorem jcStar_collision {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    Probability (jcStar b) ∧ FullSupport (jcStar b) ∧
    Probability (recode flip (jcStar b)) ∧ FullSupport (recode flip (jcStar b)) ∧
    (∀ q : Tensor, PairGram q → b^2 / 2 ≤ tv (recode flip (jcStar b)) q) ∧
    (∀ r : ℕ,
      rankDistances r (flat0 (recode flip (jcStar b))) = rankDistances r (flat0 (jcStar b)) ∧
      rankDistances r (flat1 (recode flip (jcStar b))) = rankDistances r (flat1 (jcStar b)) ∧
      rankDistances r (flat2 (recode flip (jcStar b))) = rankDistances r (flat2 (jcStar b))) := by
  sorry

theorem obstruction_probability {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Probability (obstruction a) ∧ FullSupport (obstruction a) := by
  sorry

theorem obstruction_marginals (a : ℝ) (i : State) :
    marginal0 (obstruction a) i = 1/4 ∧ marginal1 (obstruction a) i = 1/4 ∧
    marginal2 (obstruction a) i = 1/4 ∧ marginal3 (obstruction a) i = 1/4 := by
  sorry

theorem obstruction_ranks (a : ℝ) :
    (flat0 (obstruction a)).rank ≤ 2 ∧ (flat1 (obstruction a)).rank ≤ 2 ∧
    (flat2 (obstruction a)).rank ≤ 2 := by
  sorry

theorem obstruction_contrast (a : ℝ) : contrast (obstruction a) = -a := by
  sorry

theorem obstruction_exact_Gram_distance {a : ℝ} (ha : 0 ≤ a) :
    IsLeast {d : ℝ | ∃ q : Tensor, Probability q ∧ PairGram q ∧
      tv (obstruction a) q = d} (a / 2) := by
  sorry

end SVDSeparationChallenge
