module

public import NetworkMoments.Graph
public import NetworkMoments.Rows
public import NetworkMoments.Local
public import NetworkMoments.Tags
public import NetworkMoments.Factor
public import NetworkMoments.Pattern
public import NetworkMoments.Masks
public import NetworkMoments.Mixture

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

omit [Fintype V] [DecidableEq α] in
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

open scoped symmDiff

section
variable {α κ τ ι ι' : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [DecidableEq τ]
theorem average_tally (s : Finset ι) (t : Finset ι') (A : ι → Row α κ τ)
    (B : ι' → Row α κ τ) : average (tally s t A B) = contract s t A B := by
  exact NetworkMoments.average_tally s t A B
end

section
variable {α κ τ ι ι' : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [DecidableEq τ]
omit [DecidableEq α] [Fintype κ] in
theorem joint_tally (s : Finset ι) (t : Finset ι') (A : ι → Row α κ τ)
    (B : ι' → Row α κ τ) (e : Equiv.Perm α) :
    (tally s t A B e)^2 = tally (s ×ˢ s) (t ×ˢ t) (joint A) (joint B) e := by
  exact NetworkMoments.joint_tally s t A B e
end

section
variable {α κ τ ι ι' : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [DecidableEq τ]
theorem variance_tally (s : Finset ι) (t : Finset ι') (A : ι → Row α κ τ)
    (B : ι' → Row α κ τ) :
    variance (tally s t A B) = jointContract s t A B - (contract s t A B)^2 := by
  exact NetworkMoments.variance_tally s t A B
end

section
variable {α I τ : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
omit [DecidableEq I] in
theorem marks_match (u v : I → α) (e : Equiv.Perm α) :
    (∀ a, marks u (e a) = marks v a) ↔ v = e.symm ∘ u := by
  exact NetworkMoments.marks_match u v e
end

section
variable {α I τ : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
variable [Fintype α] [DecidableEq τ]
theorem local_affine (s : Finset (I → α)) (A B : (I → α) → τ) (e : Equiv.Perm α) :
    localDistance s A B e =
      2 * s.card + (-2) * tally s univ (displayRow A) (displayRow B) e := by
  exact NetworkMoments.local_affine s A B e
end

section
variable {α I τ : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
variable [Fintype α] [DecidableEq τ]
theorem local_mean (s : Finset (I → α)) (A B : (I → α) → τ) :
    average (localDistance s A B) =
      2 * s.card - 2 * contract s univ (displayRow A) (displayRow B) := by
  exact NetworkMoments.local_mean s A B
end

section
variable {α I τ : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
variable [Fintype α] [DecidableEq τ]
theorem local_variance (s : Finset (I → α)) (A B : (I → α) → τ) :
    variance (localDistance s A B) =
      4 * (jointContract s univ (displayRow A) (displayRow B) -
        (contract s univ (displayRow A) (displayRow B))^2) := by
  exact NetworkMoments.local_variance s A B
end

section

theorem tag_difference {ι τ : Type*} [DecidableEq ι] [DecidableEq τ]
    (s : Finset ι) (A B : ι → τ) :
    (s.image (fun i => (i, A i)) \ s.image (fun i => (i, B i))).card =
      (s.filter (fun i => A i ≠ B i)).card := by
  exact NetworkMoments.tag_difference s A B
end

section

theorem trinet_identity {α τ : Type*} [DecidableEq α] [DecidableEq τ]
    (s : Finset (Fin 3 → α)) (A B : (Fin 3 → α) → τ) (e : Equiv.Perm α) :
    ((s.image (fun u => (u, A u)) ∆
      s.image (fun u => (u, B (e.symm ∘ u)))).card : ℚ) = localDistance s A B e := by
  exact NetworkMoments.trinet_identity s A B e
end

section

theorem free_weight {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (f : α → κ) (b : κ) (h : ∀ x y, f x = f y → f x ≠ b → x = y) :
    profileWeight (Fintype.card α) (colourProfile f) =
      ((colourProfile f b).factorial : ℚ) / (Fintype.card α).factorial := by
  exact NetworkMoments.free_weight f b h
end

section
variable {α I : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
variable [Fintype α]
theorem marks_weight (u : I → α) :
    profileWeight (Fintype.card α) (colourProfile (marks u)) =
      ((colourProfile (marks u) ∅).factorial : ℚ) / (Fintype.card α).factorial := by
  exact NetworkMoments.marks_weight u
end

section
variable {α I : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
variable [Fintype α]
theorem paired_weight (u v : I → α) :
    profileWeight (Fintype.card α) (colourProfile (fun x => (marks u x, marks v x))) =
      ((colourProfile (fun x => (marks u x, marks v x)) (∅,∅)).factorial : ℚ) /
        (Fintype.card α).factorial := by
  exact NetworkMoments.paired_weight u v
end

section

theorem extend_pattern {α J : Type*} [Finite J] (f g : J → α)
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ e : Equiv.Perm α, ∀ i, e (f i) = g i := by
  exact NetworkMoments.extend_pattern f g h
end

section

theorem mask_iff {α I : Type*} [Fintype I] [DecidableEq α]
    (u v w z : I → α) (hu : Function.Injective u) (hv : Function.Injective v)
    (hw : Function.Injective w) (hz : Function.Injective z) :
    coincidence (u,v) = coincidence (w,z) ↔
      ∃ e : Equiv.Perm α, (∀ i, e (u i) = w i) ∧ (∀ j, e (v j) = z j) := by
  exact NetworkMoments.mask_iff u v w z hu hv hw hz
end

section
variable {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
theorem marginal_dot (s t : Finset (I → α)) (P : Finset (I × I)) :
    (∑ d ∈ s.image (leftAxis P), (histogram s (leftAxis P) d : ℚ) *
      histogram t (rightAxis P) d) =
    ∑ z ∈ s ×ˢ t, if P ⊆ coincidence z then (1 : ℚ) else 0 := by
  exact NetworkMoments.marginal_dot s t P
end

section
variable {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
theorem exact_coincidences (s t : Finset (I → α)) (P : Finset (I × I)) :
    (histogram (s ×ˢ t) coincidence P : ℚ) =
    (∑ d ∈ s.image (leftAxis P), (histogram s (leftAxis P) d : ℚ) *
      histogram t (rightAxis P) d) -
    ∑ Q ∈ ((s ×ˢ t).image coincidence).filter (fun Q => P ⊂ Q),
      (histogram (s ×ˢ t) coincidence Q : ℚ) := by
  exact NetworkMoments.exact_coincidences s t P
end

section

theorem average_shift {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℚ) (c : ℚ) :
    average (fun w => (f w - c)^2) = variance f + (average f - c)^2 := by
  exact NetworkMoments.average_shift f c
end

section

theorem shape_moments {S Ω : Type*} [Fintype S] [Fintype Ω] [Nonempty Ω]
    (p : S → ℚ) (f : S → Ω → ℚ) (m v : S → ℚ)
    (hm : ∀ i, average (f i) = m i) (hv : ∀ i, variance (f i) = v i) :
    mixedMean p f = ∑ i, p i * m i ∧
    mixedVariance p f = ∑ i, p i * (v i + (m i - ∑ j, p j * m j)^2) := by
  exact NetworkMoments.shape_moments p f m v hm hv
end

end NetworkMomentsChallenge
