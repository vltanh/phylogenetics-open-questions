module

public import NetworkMoments.Graph

@[expose] public section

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
  exact NetworkMoments.colour_preserving_card f g

theorem average_colour_match [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (f g : α → κ) :
    average (fun e : Equiv.Perm α => if (∀ a, f (e a) = g a) then 1 else 0) =
      colourProbability f g := by
  exact NetworkMoments.average_colour_match f g

end

section
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem card_features (c : Finset α → ℕ) :
    (featureFamily c).card = ∑ A, c A := by
  exact NetworkMoments.card_features c

theorem overlap_features (c d : Finset α → ℕ) (e : Equiv.Perm α) :
    overlap (featureFamily c) (featureFamily d) e =
      ∑ A, (min (c A) (d (A.map e.symm.toEmbedding)) : ℚ) := by
  exact NetworkMoments.overlap_features c d e

theorem distance_is_multiset_RF (c d : Finset α → ℕ) (e : Equiv.Perm α) :
    distance (featureFamily c) (featureFamily d) e =
      ∑ A, |(c A : ℚ) - d (A.map e.symm.toEmbedding)| := by
  exact NetworkMoments.distance_is_multiset_RF c d e

end

section


theorem histogram_contraction {ι ι' κ : Type*} [DecidableEq κ]
    (s : Finset ι) (t : Finset ι') (f : ι → κ) (g : ι' → κ) (w : κ → ℚ) :
    (∑ x ∈ s, ∑ y ∈ t, if f x = g y then w (f x) else 0) =
      ∑ k ∈ s.image f, (histogram s f k : ℚ) * histogram t g k * w k := by
  exact NetworkMoments.histogram_contraction s t f g w

end

section
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem firstMoment_histogram (F G : Finset (Feature α)) :
    firstMoment F G =
      ∑ k ∈ F.image firstKey,
        (histogram F firstKey k : ℚ) * histogram G firstKey k *
          profileWeight (Fintype.card α) k.2 := by
  exact NetworkMoments.firstMoment_histogram F G

theorem secondMoment_histogram (F G : Finset (Feature α)) :
    secondMoment F G =
      ∑ k ∈ (F ×ˢ F).image pairKey,
        (histogram (F ×ˢ F) pairKey k : ℚ) * histogram (G ×ˢ G) pairKey k *
          profileWeight (Fintype.card α) k.2 := by
  exact NetworkMoments.secondMoment_histogram F G

theorem pair_histogram_support_bound (F : Finset (Feature α)) :
    ((F ×ˢ F).image pairKey).card ≤ F.card^2 := by
  exact NetworkMoments.pair_histogram_support_bound F

end

section
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem multiset_RF_mean (c d : Finset α → ℕ) :
    average (fun e : Equiv.Perm α =>
      ∑ A, |(c A : ℚ) - d (A.map e.symm.toEmbedding)|) =
      ((∑ A, c A : ℕ) : ℚ) + ((∑ A, d A : ℕ) : ℚ) -
        2 * firstMoment (featureFamily c) (featureFamily d) := by
  exact NetworkMoments.multiset_RF_mean c d

theorem multiset_RF_variance (c d : Finset α → ℕ) :
    variance (fun e : Equiv.Perm α =>
      ∑ A, |(c A : ℚ) - d (A.map e.symm.toEmbedding)|) =
      4 * (secondMoment (featureFamily c) (featureFamily d) -
        (firstMoment (featureFamily c) (featureFamily d))^2) := by
  exact NetworkMoments.multiset_RF_variance c d

end

section
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

theorem graphCluster_relabel (E : V → V → Prop) (leaf : α → V)
    (e : Equiv.Perm α) (v : V) :
    graphCluster E (fun x => leaf (e.symm x)) v =
      (graphCluster E leaf v).map e.toEmbedding := by
  exact NetworkMoments.graphCluster_relabel E leaf e v

theorem graphMultiplicity_relabel (E : V → V → Prop) (leaf : α → V)
    (e : Equiv.Perm α) (A : Finset α) :
    graphMultiplicity E (fun x => leaf (e.symm x)) A =
      graphMultiplicity E leaf (A.map e.symm.toEmbedding) := by
  exact NetworkMoments.graphMultiplicity_relabel E leaf e A

end

end
end NetworkMomentsChallenge
