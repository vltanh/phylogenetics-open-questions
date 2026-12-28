import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter

namespace UnboundedEdges

/-- A fixed, positive stationary law for an equal-input substitution model. -/
structure Stationary (S : Type*) [Fintype S] where
  prob : S → ℝ
  nonneg : ∀ s, 0 ≤ prob s
  total : ∑ s, prob s = 1
  lower : ℝ
  lower_pos : 0 < lower
  lower_le : ∀ s, lower ≤ prob s

def average {S : Type*} [Fintype S] (π : Stationary S) (f : S → ℝ) : ℝ :=
  ∑ s, π.prob s * f s

/-- Retain the parental state with probability x; otherwise redraw from π. -/
def refresh {S : Type*} [Fintype S] (π : Stationary S)
    (x : ℝ) (f : S → ℝ) (s : S) : ℝ :=
  x * f s + (1 - x) * average π f

/-- A rooted binary pruning expression. Every node carries its incoming edge.
The incoming edge at the root is harmless under the stationary root average. -/
inductive Tree (E A : Type*)
  | leaf (edge : E) (taxon : A)
  | fork (edge : E) (left right : Tree E A)

def Tree.leaves {E A : Type*} : Tree E A → ℕ
  | .leaf _ _ => 1
  | .fork _ l r => l.leaves + r.leaves

def Tree.edges {E A : Type*} : Tree E A → ℕ
  | .leaf _ _ => 1
  | .fork _ l r => 1 + l.edges + r.edges

def Cube {E : Type*} (z : E → ℝ) : Prop := ∀ e, 0 ≤ z e ∧ z e ≤ 1

/-- Pendant fidelity is u*z; interior fidelity is z. Thus z ranges over one
fixed cube, and z=0 includes the limit of an infinitely long edge. -/
def prune {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (u : ℝ) (z : E → ℝ) (y : A → S) : Tree E A → S → ℝ
  | .leaf e a => refresh π (u * z e) (fun s => if s = y a then 1 else 0)
  | .fork e l r => refresh π (z e) (fun s => prune π u z y l s * prune π u z y r s)

def siteProb {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (u : ℝ) (t : Tree E A) (z : E → ℝ) (y : A → S) : ℝ :=
  average π (prune π u z y t)

def floorProb {S : Type*} [Fintype S] (π : Stationary S) (u : ℝ) (n : ℕ) : ℝ :=
  ((1 - u) * π.lower) ^ n

def loss {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (u : ℝ) (t : Tree E A) (z : E → ℝ) (y : A → S) : ℝ :=
  -Real.log (siteProb π u t z y)

def Stochastic {S E : Type*} [Fintype S] (P : E → S → S → ℝ) : Prop :=
  (∀ e s v, 0 ≤ P e s v) ∧ ∀ e s, ∑ v, P e s v = 1

def LeafFloor {S E A : Type*} (P : E → S → S → ℝ) (c : ℝ) : Tree E A → Prop
  | .leaf e _ => ∀ s v, c ≤ P e s v
  | .fork _ l r => LeafFloor P c l ∧ LeafFloor P c r

/-- Ordinary Markov pruning for arbitrary edge transition matrices. -/
def matrixPrune {S E A : Type*} [Fintype S]
    (P : E → S → S → ℝ) (y : A → S) : Tree E A → S → ℝ
  | .leaf e a => fun s => P e s (y a)
  | .fork e l r => fun s => ∑ v, P e s v * (matrixPrune P y l v * matrixPrune P y r v)

def matrixProb {S E A : Type*} [Fintype S] (π : Stationary S)
    (t : Tree E A) (P : E → S → S → ℝ) (y : A → S) : ℝ :=
  average π (matrixPrune P y t)

def matrixLoss {S E A : Type*} [Fintype S] (π : Stationary S)
    (t : Tree E A) (P : E → S → S → ℝ) (y : A → S) : ℝ :=
  -Real.log (matrixProb π t P y)

def gridPoint {E : Type*} (q : ℕ) (v : E → Fin (q + 1)) : E → ℝ :=
  fun e => (v e : ℕ) / (q : ℝ)

def empirical {Ω B : Type*} {N : ℕ} (Y : Fin N → Ω → B)
    (f : B → ℝ) (ω : Ω) : ℝ := (∑ i, f (Y i ω)) / (N : ℝ)

def population {Ω B : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (Y : Fin N → Ω → B) (f : B → ℝ) : ℝ :=
  (∑ i, ∫ ω, f (Y i ω) ∂μ) / (N : ℝ)

/-- The uniform event includes every topology and every finite or infinite edge. -/
def badEvent {S E A T Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace Ω] {N : ℕ} (π : Stationary S) (u : ℝ)
    (trees : T → Tree E A) (μ : Measure Ω) (Y : Fin N → Ω → (A → S))
    (b : ℝ) : Set Ω :=
  {ω | ∃ τ z, Cube z ∧
    b < |empirical Y (loss π u (trees τ) z) ω -
      population μ Y (loss π u (trees τ) z)|}

def approximateMinimizer {Θ : Type*} (L R : Θ → ℝ)
    (regWeight η : ℝ) (θ : Θ) : Prop :=
  ∀ x, L θ + regWeight * R θ ≤ L x + regWeight * R x + η

end UnboundedEdges
-- END SHARED DEFINITIONS
