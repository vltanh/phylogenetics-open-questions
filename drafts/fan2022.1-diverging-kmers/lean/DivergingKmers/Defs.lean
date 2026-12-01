import Mathlib

/-! Definitions shared by the proof library and independent Challenge.
The moment polynomial is derived from the finite iid sign law in `PairLaw`.
No field below assumes a covariance or reconstruction conclusion. -/
noncomputable section
open scoped BigOperators symmDiff
namespace DivergingKmers

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonnegative : ∀ ω, 0 ≤ weight ω
  normalized : ∑ ω, weight ω = 1

def expect {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, P.weight ω * f ω

def eventMass {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (E : Ω → Prop) : ℝ :=
  by classical exact ∑ ω, if E ω then P.weight ω else 0

def variance {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  expect P (fun ω => (f ω - expect P f) ^ 2)

def sign (b : Bool) : ℝ := if b then -1 else 1

def siteWeight (ρ : ℝ) (z : Bool × Bool) : ℝ :=
  (1 + ρ * sign z.1 * sign z.2) / 4

def iidWeight {I : Type*} [Fintype I] (ρ : ℝ) (z : I → Bool × Bool) : ℝ :=
  ∏ i, siteWeight ρ (z i)

def character {I : Type*} [DecidableEq I] (F : Finset I) (x : I → Bool) : ℝ :=
  ∏ i ∈ F, sign (x i)

def edge (i r : ℕ) : Finset ℕ := {i, i+r}

abbrev touches (i r p s : ℕ) : Prop :=
  i = p ∨ i = p+s ∨ i+r = p ∨ i+r = p+s

abbrev edgeMatch (i r p s j u : ℕ) : Prop :=
  edge i r ∆ edge p s = edge j r ∆ edge u s

def moment (ρ : ℝ) (F G : Finset ℕ) : ℝ :=
  if F = G then ρ ^ F.card else 0

def fourthMoment (ρ : ℝ) (i r p s j u : ℕ) : ℝ :=
  moment ρ (edge i r ∆ edge p s) (edge j r ∆ edge u s)

def fiber (L i r p s : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range L).product (Finset.range L)).filter
    (fun z => edgeMatch i r p s z.1 z.2)

def fiberMoment (ρ : ℝ) (L i r p s : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L, ∑ u ∈ Finset.range L, fourthMoment ρ i r p s j u

def covariancePolynomial (ρ : ℝ) (L r s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, ∑ p ∈ Finset.range L,
    (fiberMoment ρ L i r p s - ρ ^ 4)

def averagedVariancePolynomial (ρ : ℝ) (L R : ℕ) : ℝ :=
  (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
      covariancePolynomial ρ L (r+1) (s+1)) / ((R:ℝ) * L) ^ 2

def block (x : ℕ → Bool) (i k : ℕ) : Fin k → Bool := fun j => x (i+j)

def histogram {A : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ → A) (L : ℕ) (a : A) : ℕ :=
  ((Finset.range L).filter (fun i => v i = a)).card

def spectrum (x : ℕ → Bool) (m k : ℕ) (w : Fin k → Bool) : ℕ :=
  histogram (fun i => block x i k) (m+1-k) w

def «prefix» {k : ℕ} (w : Fin (k+1) → Bool) : Fin k → Bool :=
  fun j => w ⟨j, by omega⟩

def suffix {k : ℕ} (w : Fin (k+1) → Bool) : Fin k → Bool :=
  fun j => w ⟨j+1, by omega⟩

def flow {k : ℕ} (c : (Fin (k+1) → Bool) → ℕ) (v : Fin k → Bool) : ℤ :=
  ∑ w, (c w : ℤ) *
    ((if «prefix» w = v then 1 else 0) - (if suffix w = v then 1 else 0))

def lagSum (x : ℕ → Bool) (L r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, sign (x i) * sign (x (i+r))

abbrev PeriodicWord (a h : ℕ) (x : Fin (a+h) → Bool) : Prop :=
  ∀ i : Fin h, x ⟨a+i, by omega⟩ = x ⟨i, by omega⟩

def riskBudget (n m k : ℕ) (ε : ℝ) : ℝ :=
  n / (2:ℝ)^(k-1) + (n.choose 2 : ℝ) *
    (3 / ((min (k-1) (m/2) : ℕ) : ℝ) +
      4 / ((m-min (k-1) (m/2) : ℕ) : ℝ)) / ε^2

end DivergingKmers
