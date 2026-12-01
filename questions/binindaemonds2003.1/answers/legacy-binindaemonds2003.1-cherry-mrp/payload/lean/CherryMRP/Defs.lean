import Mathlib

/-!
Rooted phylogenetic trees are represented by their full laminar cluster families,
including singleton leaves and the full taxon set. A change on the edge entering
cluster C flips exactly the states of its descendant leaves C. The full-set edge
is the edge to the fixed state-0 artificial outgroup. Thus `fitchScore` is literal
minimum-change binary parsimony, written in edge-flip coordinates.
-/
namespace CherryMRP
noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Finset (Finset α)

def Laminar (H : Family α) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def IsHierarchy (X : Finset α) (H : Family α) : Prop :=
  X ∈ H ∧
  (∀ x ∈ X, ({x} : Finset α) ∈ H) ∧
  (∀ A ∈ H, A.Nonempty ∧ A ⊆ X) ∧ Laminar H

/-- Observed 1-states after the selected edge changes, starting at outgroup 0. -/
def leafStates (X : Finset α) (changes : Family α) : Finset α :=
  X.filter fun x => (changes.filter fun C => x ∈ C).card % 2 = 1

def Feasible (X : Finset α) (H : Family α) (A : Finset α) (k : ℕ) : Prop :=
  ∃ changes : Family α, changes ⊆ H ∧ changes.card = k ∧ leafStates X changes = A

/-- The otherwise branch is irrelevant for valid trees and pair characters. -/
def fitchScore (X : Finset α) (H : Family α) (A : Finset α) : ℕ := by
  classical
  exact if h : ∃ k, Feasible X H A k then Nat.find h else 0

def pairs (X : Finset α) : Family α := X.powersetCard 2

def Matching (M : Family α) : Prop :=
  (∀ e ∈ M, e.card = 2) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)

def matchingFamily (E : Family α) : Finset (Family α) := by
  classical
  exact E.powerset.filter Matching

def weight (w : Finset α → ℚ) (M : Family α) : ℚ := ∑ e ∈ M, w e

def matchingNumber (E : Family α) (w : Finset α → ℚ) : ℚ := by
  classical
  exact ((matchingFamily E).image (weight w)).max' (by
    apply Finset.Nonempty.image
    exact ⟨∅, by simp [matchingFamily, Matching]⟩)

def MaxMatching (E : Family α) (w : Finset α → ℚ) (M : Family α) : Prop :=
  M ⊆ E ∧ Matching M ∧ weight w M = matchingNumber E w

def cherries (X : Finset α) (H : Family α) : Family α :=
  (pairs X).filter fun e => e ∈ H

def starMatching (X : Finset α) (M : Family α) : Family α :=
  insert X ((X.image fun x => ({x} : Finset α)) ∪ M)

def withClade (X C : Finset α) (M : Family α) : Family α :=
  insert C (starMatching X M)

def splitPairs (X C : Finset α) : Family α :=
  pairs C ∪ pairs (X \ C)

def totalWeight (X : Finset α) (w : Finset α → ℚ) : ℚ := weight w (pairs X)

def mrpScore (X : Finset α) (w : Finset α → ℚ) (H : Family α) : ℚ :=
  ∑ e ∈ pairs X, w e * (fitchScore X H e : ℚ)

def nontrivialClusters (X : Finset α) (H : Family α) : Family α :=
  H.filter fun C => 2 ≤ C.card ∧ C ≠ X

def CherrySource (X : Finset α) (H : Family α) : Prop :=
  IsHierarchy X H ∧ ∀ C ∈ nontrivialClusters X H, C.card = 2

def profileWeight {ι : Type*} (I : Finset ι) (a : ι → ℚ)
    (X : Finset α) (input : ι → Family α) (e : Finset α) : ℚ :=
  ∑ i ∈ I, if e ∈ nontrivialClusters X (input i) then a i else 0

def profileScore {ι : Type*} (I : Finset ι) (a : ι → ℚ)
    (X : Finset α) (input : ι → Family α) (H : Family α) : ℚ :=
  ∑ i ∈ I, a i * ∑ e ∈ nontrivialClusters X (input i), (fitchScore X H e : ℚ)

def Optimal (X : Finset α) (w : Finset α → ℚ) (H : Family α) : Prop :=
  IsHierarchy X H ∧ ∀ K, IsHierarchy X K → mrpScore X w H ≤ mrpScore X w K

/-- Maximal hierarchies are exactly fully resolved rooted phylogenetic trees. -/
def BinaryHierarchy (X : Finset α) (H : Family α) : Prop :=
  IsHierarchy X H ∧ ∀ K, IsHierarchy X K → H ⊆ K → K = H

def BinaryOptimal (X : Finset α) (w : Finset α → ℚ) (H : Family α) : Prop :=
  BinaryHierarchy X H ∧
    ∀ K, BinaryHierarchy X K → mrpScore X w H ≤ mrpScore X w K

def Nonnegative (X : Finset α) (w : Finset α → ℚ) : Prop :=
  ∀ e ∈ pairs X, 0 ≤ w e

end
end CherryMRP
