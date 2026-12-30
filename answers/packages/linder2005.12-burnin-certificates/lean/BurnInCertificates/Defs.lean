module

public import Mathlib

open scoped Classical

@[expose] public section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

namespace BurnInCertificates

def isLaw {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def normalize {X : Type*} [Fintype X] (p : X → ℝ) (x : X) : ℝ :=
  p x / ∑ y, p y

def tv {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

def push {X : Type*} [Fintype X] (p : X → ℝ) (k : X → X → ℝ) (y : X) : ℝ :=
  ∑ x, p x * k x y

def stepList {X : Type*} [Fintype X] (k : X → X → ℝ)
    (p : X → ℝ) : ℕ → X → ℝ
  | 0 => p
  | n+1 => push (stepList k p n) k

def moment {X : Type*} [Fintype X] (prior l : X → ℝ) : ℝ := ∑ x, prior x * l x

def cellProposal {X : Type*} [Fintype X] (prior upper : X → ℝ) (y : X) : ℝ :=
  prior y * upper y / moment prior upper

def posterior {X : Type*} [Fintype X] (prior likelihood : X → ℝ) (y : X) : ℝ :=
  prior y * likelihood y / moment prior likelihood

def markStep {X : Type*} [Fintype X] (prior likelihood upper : X → ℝ)
    (jump : ℝ) (y : X) : ℝ :=
  jump * cellProposal prior upper y * (likelihood y / upper y)

/-- Histories are stored in reverse chronological order. -/
def survivalMass {X : Type*} (alive : List X → X → ℝ) : List X → ℝ
  | [] => 1
  | x :: hist => survivalMass alive hist * alive hist x

def accumulatedBudget {X : Type*} (risk : List X → ℝ) : List X → ℝ
  | [] => 1
  | _ :: hist => accumulatedBudget risk hist * (1 - risk hist)

def histories {X : Type*} {n : ℕ} (f : Fin n → X) : List X :=
  (List.ofFn f).reverse

def firstMarkMass {X : Type*} [Fintype X] (alive marked : List X → X → ℝ)
    (allowed : List X → Prop) (m : ℕ) (y : X) : ℝ :=
  ∑ n ∈ Finset.range m, ∑ f : Fin n → X,
    let hist := histories f
    if allowed hist then survivalMass alive hist * marked hist y else 0

def crossingFailureMass {X : Type*} [Fintype X] (alive : List X → X → ℝ)
    (risk : List X → ℝ) (δ : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range m, ∑ f : Fin (n+1) → X,
    let hist := histories f
    if accumulatedBudget risk hist ≤ δ ∧ δ < accumulatedBudget risk hist.tail
    then survivalMass alive hist else 0

def commonComponent {X : Type*} (target : X → ℝ) (retained : X → X → ℝ)
    (α : ℝ) (x y : X) : ℝ := α * target y + (1-α) * retained x y

def restrictedLaw {X : Type*} [Fintype X] (p : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  normalize (fun y => if y ∈ A then p y else 0) x

abbrev Nucleotide := Fin 4

def jc (z : ℝ) (a b : Nucleotide) : ℝ :=
  if a = b then (1+3*z)/4 else (1-z)/4

def pairProbability (v : ℝ) (a b : Nucleotide) : ℝ := jc v a b / 4

def pointMass {X : Type*} (x y : X) : ℝ := if x = y then 1 else 0

def mhStep {X : Type*} [Fintype X] (w : X → ℝ) (q : X → X → ℝ) (x y : X) : ℝ :=
  if x = y then 1 - ∑ z, if z = x then 0 else q x z * min 1 (w z / w x)
  else q x y * min 1 (w y / w x)

end BurnInCertificates
