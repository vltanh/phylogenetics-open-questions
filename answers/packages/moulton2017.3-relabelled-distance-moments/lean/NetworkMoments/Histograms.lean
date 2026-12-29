module

public import NetworkMoments.Moments

@[expose] public section

namespace NetworkMoments

open Finset
noncomputable section

/-- Contract a matching kernel by its keys. No pair of entries with different keys is visited. -/
theorem histogram_contraction {ι ι' κ : Type*} [DecidableEq κ]
    (s : Finset ι) (t : Finset ι') (f : ι → κ) (g : ι' → κ) (w : κ → ℚ) :
    (∑ x ∈ s, ∑ y ∈ t, if f x = g y then w (f x) else 0) =
      ∑ k ∈ s.image f, (histogram s f k : ℚ) * histogram t g k * w k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := f) (t := s.image f) (fun x hx => Finset.mem_image_of_mem f hx)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' (x : ι) (hx : x ∈ s.filter (fun x => f x = k)) :
      (∑ y ∈ t, if f x = g y then w (f x) else 0) =
      (histogram t g k : ℚ) * w k := by
    rw [(Finset.mem_filter.mp hx).2]
    simp [histogram, Finset.sum_ite, eq_comm]
  calc
    _ = ∑ x ∈ s.filter (fun x => f x = k), (histogram t g k : ℚ) * w k :=
      Finset.sum_congr rfl hk'
    _ = _ := by simp [histogram, mul_assoc]

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem firstKernel_key (x y : Feature α) :
    firstKernel x y = if firstKey x = firstKey y then
      profileWeight (Fintype.card α) (firstKey x).2 else 0 := by
  classical
  by_cases hk : x.2 = y.2 <;>
    by_cases hp : colourProfile (membershipColour x.1) =
        colourProfile (membershipColour y.1) <;>
    simp [firstKernel, colourProbability, firstKey, profileWeight, hk, hp]

theorem secondKernel_key (x x' y y' : Feature α) :
    secondKernel x x' y y' = if pairKey (x,x') = pairKey (y,y') then
      profileWeight (Fintype.card α) (pairKey (x,x')).2 else 0 := by
  classical
  by_cases hk : x.2 = y.2 <;> by_cases hl : x'.2 = y'.2 <;>
    by_cases hp : colourProfile (pairColour x.1 x'.1) =
        colourProfile (pairColour y.1 y'.1) <;>
    simp [secondKernel, colourProbability, pairKey, profileWeight, hk, hl, hp]

/-- The first formula uses only the size/level histogram of each input separately. -/
theorem firstMoment_histogram (F G : Finset (Feature α)) :
    firstMoment F G =
      ∑ k ∈ F.image firstKey,
        (histogram F firstKey k : ℚ) * histogram G firstKey k *
          profileWeight (Fintype.card α) k.2 := by
  unfold firstMoment
  simp_rw [firstKernel_key]
  exact histogram_contraction F G firstKey firstKey
    (fun k => profileWeight (Fintype.card α) k.2)

/-- The second formula contracts two separately built ordered-pair histograms. -/
theorem secondMoment_histogram (F G : Finset (Feature α)) :
    secondMoment F G =
      ∑ k ∈ (F ×ˢ F).image pairKey,
        (histogram (F ×ˢ F) pairKey k : ℚ) * histogram (G ×ˢ G) pairKey k *
          profileWeight (Fintype.card α) k.2 := by
  have h := histogram_contraction (F ×ˢ F) (G ×ˢ G) pairKey pairKey
    (fun k => profileWeight (Fintype.card α) k.2)
  simpa only [Finset.sum_product, ← secondKernel_key, secondMoment] using h

theorem pair_histogram_support_bound (F : Finset (Feature α)) :
    ((F ×ˢ F).image pairKey).card ≤ F.card^2 := by
  calc
    _ ≤ (F ×ˢ F).card := Finset.card_image_le
    _ = F.card^2 := by simp [pow_two]

end
end NetworkMoments
