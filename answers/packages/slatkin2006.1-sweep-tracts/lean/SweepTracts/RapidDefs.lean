module

public import SweepTracts.GrowthDefs
public import SweepTracts.CountDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts


def proportion (n : ℕ) (c : Bool) (k : ℕ) : ℝ :=
  if c then (k:ℝ)/n else ((n:ℝ)-k)/n

/-- The count process runs forward from B to 0. A test at an older
generation may weight the one-step reproduction identity. -/
def countLaw {Ω : Type*} [Fintype Ω] (n B : ℕ) (w : ℝ)
    (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) : Prop :=
  (∀ o, 0 ≤ μ o) ∧ (∑ o, μ o = 1) ∧
  (∀ o, K o B = 1) ∧ (∀ o, ∀ i ≤ B, K o i ≤ n) ∧
  ∀ j i : ℕ, j < i → i ≤ B → ∀ F G : ℕ → ℝ,
    ∑ o, μ o * F (K o i) * G (K o j) =
    ∑ o, μ o * F (K o i) *
      ∑ a ∈ Finset.range (n+1), offspringLaw n w (K o (j+1)) a * G a

def rareThenLarge (n m : ℕ) (r u : ℝ) (K : ℕ → ℕ) (c : Bool) (i j : ℕ) : ℝ :=
  if j ≤ i ∧ i ≤ j+2*m ∧ proportion n c (K i) ≤ r ∧ u < proportion n c (K j)
  then 1 else 0

def violations (n B m : ℕ) (r u : ℝ) (K : ℕ → ℕ) : ℝ :=
  ∑ c : Bool, ∑ i ∈ Finset.range (B+1), ∑ j ∈ Finset.range (B+1),
    rareThenLarge n m r u K c i j

def outlierBound (B m : ℕ) (w r u : ℝ) : ℝ :=
  2 * (B+1:ℝ)^2 * w^(2*m) * r / u

def fixedWeight {Ω : Type*} (n : ℕ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (o : Ω) : ℝ :=
  if K o 0 = n then μ o else 0

def residualGain {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] (B : ℕ)
    (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (g : Ω → ℕ → A → Bool) (x y : Ω → A) (t v : ℝ) : ℝ :=
  1 - (∑ o, fixedWeight (Fintype.card A) μ K o * selectedFailure t (g o) B (x o) (y o)) /
    ((∑ o, fixedWeight (Fintype.card A) μ K o)*v^B)

def remainder (n B m k : ℕ) (w R u q : ℝ) : ℝ :=
  2*k*((m+1:ℝ)*u+m*(1/R)) + outlierBound B m w (R/n) u / q

end SweepTracts
