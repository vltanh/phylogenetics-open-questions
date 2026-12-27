module

public import Mathlib

@[expose] public section

/-! Exact finite averages; no probability model or network invariant is assumed. -/
namespace NetworkMoments

open Finset

noncomputable section

def average {Ω : Type*} [Fintype Ω] (f : Ω → ℚ) : ℚ :=
  (∑ ω, f ω) / Fintype.card Ω

def variance {Ω : Type*} [Fintype Ω] (f : Ω → ℚ) : ℚ :=
  average (fun ω => (f ω - average f) ^ 2)

def colourProfile {α κ : Type*} [Fintype α] [DecidableEq κ]
    (f : α → κ) (c : κ) : ℕ :=
  (Finset.univ.filter (fun a => f a = c)).card

def colourPreserving {α κ : Type*} (f g : α → κ) :=
  {e : Equiv.Perm α // ∀ a, f (e a) = g a}

instance {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ] (f g : α → κ) :
    Fintype (colourPreserving f g) :=
  inferInstanceAs (Fintype {e : Equiv.Perm α // ∀ a, f (e a) = g a})

def colourProbability {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (f g : α → κ) : ℚ :=
  if colourProfile f = colourProfile g then
    ((∏ c, (colourProfile g c).factorial : ℕ) : ℚ) / (Fintype.card α).factorial
  else 0

def membershipColour {α : Type*} [DecidableEq α] (A : Finset α) (a : α) : Bool :=
  decide (a ∈ A)

def pairColour {α : Type*} [DecidableEq α]
    (A B : Finset α) (a : α) : Bool × Bool :=
  (membershipColour A a, membershipColour B a)

/-- A threshold copy of a cluster: `(A,k)` is present for `0 ≤ k < multiplicity A`. -/
abbrev Feature (α : Type*) := Finset α × ℕ

def featureFamily {α : Type*} [Fintype α] [DecidableEq α]
    (c : Finset α → ℕ) : Finset (Feature α) :=
  Finset.univ.biUnion (fun A => (Finset.range (c A)).image (fun k => (A,k)))

def matching {α : Type*} [DecidableEq α] (e : Equiv.Perm α)
    (x y : Feature α) : Prop :=
  x.2 = y.2 ∧ x.1 = y.1.map e.toEmbedding

instance {α : Type*} [DecidableEq α] (e : Equiv.Perm α) (x y : Feature α) :
    Decidable (matching e x y) :=
  inferInstanceAs (Decidable (x.2 = y.2 ∧ x.1 = y.1.map e.toEmbedding))

def overlap {α : Type*} [DecidableEq α]
    (F G : Finset (Feature α)) (e : Equiv.Perm α) : ℚ :=
  ∑ x ∈ F, ∑ y ∈ G, if matching e x y then 1 else 0

def distance {α : Type*} [DecidableEq α]
    (F G : Finset (Feature α)) (e : Equiv.Perm α) : ℚ :=
  F.card + G.card - 2 * overlap F G e

def firstKernel {α : Type*} [Fintype α] [DecidableEq α]
    (x y : Feature α) : ℚ :=
  if x.2 = y.2 then colourProbability (membershipColour x.1) (membershipColour y.1)
  else 0

def secondKernel {α : Type*} [Fintype α] [DecidableEq α]
    (x x' y y' : Feature α) : ℚ :=
  if x.2 = y.2 ∧ x'.2 = y'.2 then
    colourProbability (pairColour x.1 x'.1) (pairColour y.1 y'.1)
  else 0

def firstMoment {α : Type*} [Fintype α] [DecidableEq α]
    (F G : Finset (Feature α)) : ℚ :=
  ∑ x ∈ F, ∑ y ∈ G, firstKernel x y

def secondMoment {α : Type*} [Fintype α] [DecidableEq α]
    (F G : Finset (Feature α)) : ℚ :=
  ∑ x ∈ F, ∑ x' ∈ F, ∑ y ∈ G, ∑ y' ∈ G, secondKernel x x' y y'

def histogram {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (key : ι → κ) (k : κ) : ℕ :=
  (s.filter (fun x => key x = k)).card

section FeatureKeys
variable {α : Type*} [Fintype α] [DecidableEq α]

def firstKey (x : Feature α) : ℕ × (Bool → ℕ) :=
  (x.2, colourProfile (membershipColour x.1))

def pairKey (x : Feature α × Feature α) : (ℕ × ℕ) × ((Bool × Bool) → ℕ) :=
  ((x.1.2,x.2.2), colourProfile (pairColour x.1.1 x.2.1))

def profileWeight {κ : Type*} [Fintype κ] (n : ℕ) (p : κ → ℕ) : ℚ :=
  ((∏ c, (p c).factorial : ℕ) : ℚ) / n.factorial

end FeatureKeys

section GraphDefinitions
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

/-- Actual reachable leaf labels of a vertex in a finite directed graph. -/
def graphCluster (E : V → V → Prop) (leaf : α → V) (v : V) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => Relation.ReflTransGen E v (leaf x))

/-- Counts every vertex, including vertices inducing identical clusters. -/
def graphMultiplicity (E : V → V → Prop) (leaf : α → V) (A : Finset α) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => graphCluster E leaf v = A)).card

end GraphDefinitions

end
end NetworkMoments
