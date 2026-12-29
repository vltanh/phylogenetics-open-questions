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
