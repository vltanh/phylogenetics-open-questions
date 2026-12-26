import CentroidSOCP.Projection

noncomputable section
open scoped BigOperators

namespace CentroidSOCP

section Cover
variable {E : Type*} [DecidableEq E] {C : E → E → Prop}
variable {U K A S : Finset E}

theorem completion_subset (hcover : VertexCover C U K) (hA : A ⊆ K) :
    completion C U K A ⊆ U := by
  classical
  intro e he
  simp only [completion, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at he
  rcases he with he | ⟨⟨he, _⟩, _⟩
  · exact hcover.1 (hA he)
  · exact he

theorem completion_compatible (hsym : Symmetric C) (hcover : VertexCover C U K)
    (hA : A ⊆ K) (hcompat : CompatibleSet C A) :
    CompatibleSet C (completion C U K A) := by
  classical
  intro e he f hf
  simp only [completion, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at he hf
  rcases he with he | ⟨⟨heU, heK⟩, heA⟩ <;>
    rcases hf with hf | ⟨⟨hfU, hfK⟩, hfA⟩
  · exact hcompat e he f hf
  · exact hfA e he
  · exact hsym (heA f hf)
  · by_contra hbad
    rcases hcover.2 e heU f hfU hbad with he | hf
    · exact heK he
    · exact hfK hf

theorem completion_covers (hSU : S ⊆ U) (hcompat : CompatibleSet C S) :
    S ⊆ completion C U K (S ∩ K) := by
  classical
  intro e he
  by_cases heK : e ∈ K
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, heK⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hSU he, heK⟩, ?_⟩
    intro f hf
    exact hcompat f (Finset.mem_inter.mp hf).1 e he

theorem candidate_sound (hsym : Symmetric C) (hcover : VertexCover C U K)
    (hS : S ∈ candidates C U K) : S ⊆ U ∧ CompatibleSet C S := by
  classical
  simp only [candidates, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨A, ⟨hAK, hAc⟩, rfl⟩ := hS
  exact ⟨completion_subset hcover hAK, completion_compatible hsym hcover hAK hAc⟩

/-- Every compatible support in the input union lies in one of the completions. -/
theorem candidate_covers (hSU : S ⊆ U) (hcompat : CompatibleSet C S) :
    ∃ T ∈ candidates C U K, S ⊆ T := by
  classical
  refine ⟨completion C U K (S ∩ K), ?_, completion_covers hSU hcompat⟩
  apply Finset.mem_image.mpr
  refine ⟨S ∩ K, ?_, rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
  intro e he f hf
  exact hcompat e (Finset.mem_inter.mp he).1 f (Finset.mem_inter.mp hf).1

/-- The number of candidate closed orthants is at most 2 to the cover size. -/
theorem candidate_count (C : E → E → Prop) (U K : Finset E) :
    (candidates C U K).card ≤ 2 ^ K.card := by
  classical
  unfold candidates
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq
    (Finset.card_powerset K)

end Cover

section Global
variable {E M : Type*} [Fintype E] [DecidableEq E] [Fintype M]
variable {C : E → E → Prop} {U K : Finset E}

theorem point_in_candidate {x : E → ℝ} (hx : Admissible C x) (hs : Supported U x) :
    ∃ S ∈ candidates C U K, Supported S x := by
  classical
  let S : Finset E := Finset.univ.filter (fun e => x e ≠ 0)
  have hSU : S ⊆ U := by
    intro e he
    have hne : x e ≠ 0 := (Finset.mem_filter.mp he).2
    by_contra heU
    exact hne (hs e heU)
  have hcompat : CompatibleSet C S := by
    intro e he f hf
    exact hx.2 e f (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
  obtain ⟨T, hT, hST⟩ := candidate_covers (K := K) hSU hcompat
  refine ⟨T, hT, ?_⟩
  intro e heT
  by_contra hne
  exact heT (hST (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))

/-- Optimizing on the finite candidate family is sufficient for global
optimality. This theorem proves the reduction; it does not assume that a
single selected topology contains the mean. -/
theorem global_from_candidates
    (weight : M → ℝ) (data : M → E → ℝ)
    (hw : ∀ m, 0 ≤ weight m) (hdata : ∀ m, Admissible C (data m))
    (hsupport : ∀ m, Supported U (data m)) (x : E → ℝ)
    (hlocal : ∀ S ∈ candidates C U K, ∀ y : E → ℝ,
      Admissible C y → Supported S y → frechet C weight data x ≤ frechet C weight data y) :
    ∀ y : E → ℝ, Admissible C y → frechet C weight data x ≤ frechet C weight data y := by
  intro y hy
  have hproj := restrict_admissible U hy
  obtain ⟨S, hS, hsupportS⟩ := point_in_candidate (K := K) hproj (restrict_supported U y)
  exact (hlocal S hS (restrict U y) hproj hsupportS).trans
    (frechet_restriction U weight data hw hdata hsupport hy)

end Global
end CentroidSOCP
