module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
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

-- END SHARED DEFINITIONS

namespace NetworkMomentsChallenge
open Finset NetworkMoments
noncomputable section

section
variable {α κ : Type*}

theorem colour_preserving_card [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (f g : α → κ) :
    Fintype.card (colourPreserving f g) =
      if colourProfile f = colourProfile g then
        ∏ c, (colourProfile g c).factorial else 0 := by
  sorry

theorem average_colour_match [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (f g : α → κ) :
    average (fun e : Equiv.Perm α => if (∀ a, f (e a) = g a) then 1 else 0) =
      colourProbability f g := by
  sorry

end

section
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem card_features (c : Finset α → ℕ) :
    (featureFamily c).card = ∑ A, c A := by
  sorry

theorem overlap_features (c d : Finset α → ℕ) (e : Equiv.Perm α) :
    overlap (featureFamily c) (featureFamily d) e =
      ∑ A, (min (c A) (d (A.map e.symm.toEmbedding)) : ℚ) := by
  sorry

theorem distance_is_multiset_RF (c d : Finset α → ℕ) (e : Equiv.Perm α) :
    distance (featureFamily c) (featureFamily d) e =
      ∑ A, |(c A : ℚ) - d (A.map e.symm.toEmbedding)| := by
  sorry

end

section


theorem histogram_contraction {ι ι' κ : Type*} [DecidableEq κ]
    (s : Finset ι) (t : Finset ι') (f : ι → κ) (g : ι' → κ) (w : κ → ℚ) :
    (∑ x ∈ s, ∑ y ∈ t, if f x = g y then w (f x) else 0) =
      ∑ k ∈ s.image f, (histogram s f k : ℚ) * histogram t g k * w k := by
  sorry

end

section
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem firstMoment_histogram (F G : Finset (Feature α)) :
    firstMoment F G =
      ∑ k ∈ F.image firstKey,
        (histogram F firstKey k : ℚ) * histogram G firstKey k *
          profileWeight (Fintype.card α) k.2 := by
  sorry

theorem secondMoment_histogram (F G : Finset (Feature α)) :
    secondMoment F G =
      ∑ k ∈ (F ×ˢ F).image pairKey,
        (histogram (F ×ˢ F) pairKey k : ℚ) * histogram (G ×ˢ G) pairKey k *
          profileWeight (Fintype.card α) k.2 := by
  sorry

theorem pair_histogram_support_bound (F : Finset (Feature α)) :
    ((F ×ˢ F).image pairKey).card ≤ F.card^2 := by
  sorry

end

section
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem multiset_RF_mean (c d : Finset α → ℕ) :
    average (fun e : Equiv.Perm α =>
      ∑ A, |(c A : ℚ) - d (A.map e.symm.toEmbedding)|) =
      ((∑ A, c A : ℕ) : ℚ) + ((∑ A, d A : ℕ) : ℚ) -
        2 * firstMoment (featureFamily c) (featureFamily d) := by
  sorry

theorem multiset_RF_variance (c d : Finset α → ℕ) :
    variance (fun e : Equiv.Perm α =>
      ∑ A, |(c A : ℚ) - d (A.map e.symm.toEmbedding)|) =
      4 * (secondMoment (featureFamily c) (featureFamily d) -
        (firstMoment (featureFamily c) (featureFamily d))^2) := by
  sorry

end

section
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

theorem graphCluster_relabel (E : V → V → Prop) (leaf : α → V)
    (e : Equiv.Perm α) (v : V) :
    graphCluster E (fun x => leaf (e.symm x)) v =
      (graphCluster E leaf v).map e.toEmbedding := by
  sorry

theorem graphMultiplicity_relabel (E : V → V → Prop) (leaf : α → V)
    (e : Equiv.Perm α) (A : Finset α) :
    graphMultiplicity E (fun x => leaf (e.symm x)) A =
      graphMultiplicity E leaf (A.map e.symm.toEmbedding) := by
  sorry

end

end
end NetworkMomentsChallenge
