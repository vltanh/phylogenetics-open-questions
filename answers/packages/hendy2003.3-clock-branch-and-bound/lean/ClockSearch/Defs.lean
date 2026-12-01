import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators

namespace ClockSearch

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

def PendantInterior {E A : Type*} (z : E → ℝ) : Tree E A → Prop
  | .leaf e _ => z e < 1
  | .fork _ l r => PendantInterior z l ∧ PendantInterior z r

def PendantSpans {E A M : Type*} (ranks : E → Finset M) : Tree E A → Prop
  | .leaf e _ => (ranks e).Nonempty
  | .fork _ l r => PendantSpans ranks l ∧ PendantSpans ranks r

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

def Interior {M : Type*} (z : M → ℝ) : Prop := ∀ i, 0 < z i ∧ z i < 1

def rankLift {E M : Type*} (ranks : E → Finset M) (z : M → ℝ) : E → ℝ :=
  fun e => ∏ i ∈ ranks e, z i

def rankedLikelihood {S E A M : Type*} [Fintype S] [DecidableEq S]
    {N : ℕ} (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) (z : M → ℝ) : ℝ :=
  ∏ j, siteProb π 1 t (rankLift ranks z) (data j)

def interiorize {M : Type*} (δ : ℝ) (z : M → ℝ) : M → ℝ :=
  fun i => (1-2*δ)*z i+δ

def interiorGrid {M : Type*} (q : ℕ) (v : M → Fin (q+1)) : M → ℝ :=
  fun i => ((v i : ℕ)+1 : ℝ)/((q:ℝ)+2)

def crossingRanks (m a b : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => a ≤ i.val ∧ i.val < b)

def height {m : ℕ} (δ : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if i.val < k then δ i else 0

def projectedMass {Ω X : Type*} [Fintype Ω] [DecidableEq X]
    (mass : Ω → ℝ) (observe : Ω → X) (x : X) : ℝ :=
  ∑ ω, if observe ω = x then mass ω else 0

def sampleProduct {X : Type*} {N : ℕ} (p : X → ℝ) (data : Fin N → X) : ℝ :=
  ∏ j, p (data j)

def BoxContains {M : Type*} (lo hi z : M → ℝ) : Prop :=
  ∀ i, lo i ≤ z i ∧ z i ≤ hi i

def boxCenter {M : Type*} (lo hi : M → ℝ) : M → ℝ := fun i => (lo i+hi i)/2

def gridLo {M : Type*} (q : ℕ) (v : M → Fin q) : M → ℝ :=
  fun i => (v i : ℕ)/(q:ℝ)

def gridHi {M : Type*} (q : ℕ) (v : M → Fin q) : M → ℝ :=
  fun i => ((v i : ℕ)+1:ℝ)/(q:ℝ)

def CubeLipschitz {M : Type*} (f : (M → ℝ) → ℝ) (C : ℝ) : Prop :=
  ∀ z w, Cube z → Cube w → ∀ δ : ℝ, 0 ≤ δ →
    (∀ i, |z i-w i| ≤ δ) → |f z-f w| ≤ C*δ

def upperKernel {S : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (a b : ℝ) (s v : S) : ℝ :=
  if s=v then b+(1-b)*π.prob v else (1-a)*π.prob v

def upperPrune {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (lo hi : E → ℝ) (y : A → S) : Tree E A → S → ℝ
  | .leaf e a => fun s => upperKernel π (lo e) (hi e) s (y a)
  | .fork e l r => fun s => min 1 (∑ v, upperKernel π (lo e) (hi e) s v *
      (upperPrune π lo hi y l v*upperPrune π lo hi y r v))

def upperSite {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (t : Tree E A) (lo hi : E → ℝ) (y : A → S) : ℝ :=
  average π (upperPrune π lo hi y t)
end ClockSearch
-- END SHARED DEFINITIONS
