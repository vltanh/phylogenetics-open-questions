module
public import Mathlib
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace BipartitionCover
open scoped BigOperators

/-- The established Kingman monophyly formula. `1 ≤ a < n` is required in applications. -/
def cladeFloor (n a : ℕ) : ℝ :=
  2 * (n : ℝ) / ((a : ℝ) * (a + 1) * (n.choose a : ℝ))

/-- The established star split formula, including reciprocal-monophyly subtraction. -/
def starSplit (n a : ℕ) : ℝ :=
  cladeFloor n a + cladeFloor n (n-a) - 2 / (((n:ℝ)-1) * (n.choose a:ℝ))

def denominator (n a : ℕ) : ℝ := (a:ℝ) * (a+1) * (n.choose a:ℝ)
def centralScale (m : ℕ) : ℝ := (m:ℝ) * ((2*m).choose m:ℝ)
def universalFloor (n : ℕ) : ℝ := cladeFloor n (n/2+1)

def windowUpper (m : ℕ) : ℝ := 16 / centralScale m

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- A target's presence in the current missing-target set. -/
def mark (i : I) (S : Finset I) : ℝ := if i ∈ S then 1 else 0

def missingMass (μ : FiniteLaw Ω) (hits : Ω → Finset I) (i : I) : ℝ :=
  ∑ x, μ.weight x * (if i ∉ hits x then 1 else 0)

def jointMissingMass (μ : FiniteLaw Ω) (hits : Ω → Finset I) (i j : I) : ℝ :=
  ∑ x, μ.weight x * (if i ∉ hits x ∧ j ∉ hits x then 1 else 0)

/-- Exact iid experiment: each locus deletes its reported targets from those still missing. -/
def run (μ : FiniteLaw Ω) (hits : Ω → Finset I) :
    ℕ → (Finset I → ℝ) → Finset I → ℝ
  | 0, payoff, S => payoff S
  | k+1, payoff, S => ∑ x, μ.weight x * run μ hits k payoff (S \ hits x)

def failurePayoff (S : Finset I) : ℝ := if S = ∅ then 0 else 1

def failure (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) : ℝ :=
  run μ hits k failurePayoff Finset.univ

def firstMoment (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) : ℝ :=
  run μ hits k (fun S => (S.card:ℝ)) Finset.univ

def secondMoment (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) : ℝ :=
  run μ hits k (fun S => (S.card:ℝ)^2) Finset.univ

/-- The form of compatibility relevant to two clusters on the same side of a split. -/
def NestedOrDisjoint {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- A finite positive linear functional: used only to expose a general second-moment lemma. -/
structure PositiveFunctional (X : Type*) where
  apply : (X → ℝ) → ℝ
  add : ∀ f g, apply (fun x => f x + g x) = apply f + apply g
  smul : ∀ c f, apply (fun x => c * f x) = c * apply f
  nonneg : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ apply f

noncomputable def eventMass (μ : FiniteLaw Ω) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, μ.weight x * (if E x then 1 else 0)

noncomputable def collisionMass {α : Type*} [DecidableEq α]
    (μ : FiniteLaw Ω) (E : Ω → Prop) (F : Ω → Finset (Finset α)) (A : Finset α) : ℝ :=
  eventMass μ (fun x => E x ∧ A ∈ F x)

/-- Exact expectation of a payoff on `k` independent Bernoulli(`q`) bits.
`true` records a local event that excludes a particular species split. -/
def coinRun (q : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, payoff => payoff []
  | k+1, payoff =>
      q * coinRun q k (fun xs => payoff (true :: xs)) +
      (1-q) * coinRun q k (fun xs => payoff (false :: xs))

/-- Probability that none of `M` independent rows consists entirely of bad bits.
Each row is sampled by the explicit `coinRun` experiment, with `k` loci per row. -/
def blockerSurvival (q : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | M+1 => coinRun q k (fun xs => if false ∈ xs then blockerSurvival q k M else 0)

/-- The disjoint-three-taxon MSC obstruction: no cherry merger on `f`, then
an incompatible first merger on a protected population segment of length `h`. -/
def tripleBlocker (f h : ℝ) : ℝ :=
  (2/3) * Real.exp (-f) * (1-Real.exp (-3*h))

/-- Sum of the maximal pair rates in a balanced `2^r`-taxon subtree,
including its stem population. -/
def balancedBudget : ℕ → ℝ
  | 0 => 0
  | r+1 => 2*balancedBudget r + (2:ℝ)^(r+1)*((2:ℝ)^(r+1)-1)/2

/-- Three escape events for one protected balanced block: excess early mergers,
monophyly of its designated half, or incomplete stem absorption. -/
def balancedEscape (m : ℝ) : ℝ :=
  Real.exp (-m/4) + 32*Real.exp (-m*Real.log 2) + (2*m-1)*Real.exp (-m)

/-- Compatibility of unoriented splits, represented by one side inside `U`. -/
def CompatibleSplitSides {α : Type*} [DecidableEq α]
    (U A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = U

end BipartitionCover
-- END SHARED DEFINITIONS
