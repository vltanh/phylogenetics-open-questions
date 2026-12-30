module

public import RateMoment.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def average (w r : ι → ℝ) (h : ℝ → ℝ) : ℝ := ∑ i, w i * h (r i)

def laplace (w r : ι → ℝ) (u : ℝ) : ℝ :=
  average w r (fun x => Real.exp (-u * x))

def moment (w r : ι → ℝ) (k : ℕ) : ℝ :=
  average w r (fun x => x^k)

def sameMoments (d : ℕ) (w r : ι → ℝ) (v s : κ → ℝ) : Prop :=
  ∀ k ≤ d, moment w r k = moment v s k

def letter (x : Bool) : ℝ := if x then -1 else 1

/-- The argument t is twice the physical length. -/
def edge (r t : ℝ) (x y : Bool) : ℝ :=
  (1 + letter x * letter y * Real.exp (-t * r)) / 2

/-- Root state false, singleton arm u/2 and opposite internal edge u/2 - 1. -/
def pattern (u r : ℝ) (x y z : Bool) : ℝ :=
  ∑ b : Bool, edge r (u-2) false b * edge r 2 b x * edge r 2 b y * edge r u false z

def tripod (w r : ι → ℝ) (u : ℝ) : Bool → Bool → Bool → ℝ :=
  fun x y z => average w r (fun a => pattern u a x y z)

def nodes (u : ℝ) : Fin 4 → ℝ := ![4, u, 2*u, u+4]

def sameNodes (w r : ι → ℝ) (u : ℝ) (v s : κ → ℝ) (t : ℝ) : Prop :=
  ∀ j, laplace w r (nodes u j) = laplace v s (nodes t j)

def supported (w r : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ i, 0 < w i → 0 < r i

/-- The raw moments through d and the fixed sister-pair transform. -/
def probes (d : ℕ) (x : ℝ) : (Fin (d+1) → ℝ) × ℝ :=
  (fun j => x^j.val, Real.exp (-4*x))

def represented (d : ℕ) (h : ℝ → ℝ) : Prop :=
  ∃ L : ((Fin (d+1) → ℝ) × ℝ) →ₗ[ℝ] ℝ, ∀ x : ℝ, 0 < x → h x = L (probes d x)

def identified (d : ℕ) (h : ℝ → ℝ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (w r : ι → ℝ) (v s : κ → ℝ) (u t : ℝ),
    supported w r → supported v s → 2 < u → 2 < t → sameMoments d w r v s →
      tripod w r u = tripod v s t → average w r h = average v s h

def identifiedCapped (d : ℕ) (M : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (μ : RateLaw ι) (ν : RateLaw κ) (u t : ℝ),
    Positive μ → Positive ν → secondMoment μ ≤ M → secondMoment ν ≤ M →
    2 < u → 2 < t → sameMoments d μ.weight μ.rate ν.weight ν.rate →
    tripod μ.weight μ.rate u = tripod ν.weight ν.rate t →
      average μ.weight μ.rate h = average ν.weight ν.rate h

def clockIdentified (d : ℕ) (M u : ℝ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (μ : RateLaw ι) (ν : RateLaw κ) (t : ℝ),
    Positive μ → Positive ν → secondMoment μ ≤ M → secondMoment ν ≤ M →
    2 < t → sameMoments d μ.weight μ.rate ν.weight ν.rate →
    tripod μ.weight μ.rate u = tripod ν.weight ν.rate t → u = t

end RateMoment
