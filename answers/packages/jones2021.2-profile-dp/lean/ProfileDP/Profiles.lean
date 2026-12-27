import ProfileDP.Extrema

namespace ProfileDP
noncomputable section

variable {A B C : Type*}

theorem covers_refl (S : Family A) : Covers S S := by
  intro f hf
  exact ⟨f, hf, fun _ => le_rfl⟩

theorem covers_trans {S T U : Family A} (h : Covers S T) (h' : Covers T U) :
    Covers S U := by
  intro f hf
  obtain ⟨g, hg, hfg⟩ := h f hf
  obtain ⟨u, hu, hgu⟩ := h' g hg
  exact ⟨u, hu, fun a => (hfg a).trans (hgu a)⟩

theorem equivalent_refl (S : Family A) : Equivalent S S := ⟨covers_refl S, covers_refl S⟩

theorem equivalent_symm {S T : Family A} (h : Equivalent S T) : Equivalent T S :=
  ⟨h.2, h.1⟩

theorem equivalent_trans {S T U : Family A} (h : Equivalent S T)
    (h' : Equivalent T U) : Equivalent S U :=
  ⟨covers_trans h.1 h'.1, covers_trans h'.2 h.2⟩

theorem covers_map {S T : Family A} (h : Covers S T)
    (F : (A → ℤ) → (B → ℤ))
    (hmono : ∀ f g, (∀ a, f a ≤ g a) → ∀ b, F f b ≤ F g b) :
    Covers (mapFamily F S) (mapFamily F T) := by
  classical
  intro y hy
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨g, hg, hfg⟩ := h f hf
  exact ⟨F g, Finset.mem_image.mpr ⟨g, hg, rfl⟩, hmono f g hfg⟩

theorem equivalent_map {S T : Family A} (h : Equivalent S T)
    (F : (A → ℤ) → (B → ℤ))
    (hmono : ∀ f g, (∀ a, f a ≤ g a) → ∀ b, F f b ≤ F g b) :
    Equivalent (mapFamily F S) (mapFamily F T) :=
  ⟨covers_map h.1 F hmono, covers_map h.2 F hmono⟩

theorem covers_sum {S S' T T' : Family A} (hs : Covers S S') (ht : Covers T T') :
    Covers (sumFamily S T) (sumFamily S' T') := by
  classical
  intro f hf
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  obtain ⟨u', hu', huu'⟩ := hs u hu
  obtain ⟨v', hv', hvv'⟩ := ht v hv
  refine ⟨fun a => u' a + v' a, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨(u', v'), Finset.mem_product.mpr ⟨hu', hv'⟩, rfl⟩
  · intro a
    exact add_le_add (huu' a) (hvv' a)

theorem equivalent_sum {S S' T T' : Family A}
    (hs : Equivalent S S') (ht : Equivalent T T') :
    Equivalent (sumFamily S T) (sumFamily S' T') :=
  ⟨covers_sum hs.1 ht.1, covers_sum hs.2 ht.2⟩

theorem covers_union [Fintype C] {S T : C → Family A}
    (h : ∀ c, Covers (S c) (T c)) : Covers (unionFamily S) (unionFamily T) := by
  classical
  intro f hf
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨g, hg, hfg⟩ := h c f hc
  exact ⟨g, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hg⟩, hfg⟩

theorem equivalent_union [Fintype C] {S T : C → Family A}
    (h : ∀ c, Equivalent (S c) (T c)) : Equivalent (unionFamily S) (unionFamily T) :=
  ⟨covers_union (fun c => (h c).1), covers_union (fun c => (h c).2)⟩

theorem map_family_subset {S T : Family A} (h : S ⊆ T)
    (F : (A → ℤ) → (B → ℤ)) : mapFamily F S ⊆ mapFamily F T := by
  classical
  intro y hy
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨f, h hf, rfl⟩

theorem sum_family_subset {S S' T T' : Family A} (hs : S ⊆ S') (ht : T ⊆ T') :
    sumFamily S T ⊆ sumFamily S' T' := by
  classical
  intro f hf
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hs hu, ht hv⟩, rfl⟩

theorem union_family_subset [Fintype C] {S T : C → Family A}
    (h : ∀ c, S c ⊆ T c) : unionFamily S ⊆ unionFamily T := by
  classical
  intro f hf
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hf
  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, h c hc⟩

section Finite
variable [Fintype A] [Nonempty A]

theorem compress_subset (S : Family A) : compress S ⊆ S := by
  classical
  exact Finset.filter_subset _ _

theorem compress_equivalent (S : Family A) : Equivalent (compress S) S := by
  classical
  constructor
  · intro f hf
    exact ⟨f, compress_subset S hf, fun _ => le_rfl⟩
  · intro f hf
    let K := S.filter (fun g => normalized g = normalized f)
    have hfK : f ∈ K := Finset.mem_filter.mpr ⟨hf, rfl⟩
    obtain ⟨g, hgK, hmax⟩ := Finset.exists_max_image K low ⟨f, hfK⟩
    obtain ⟨hgS, hgf⟩ := Finset.mem_filter.mp hgK
    have hgcomp : g ∈ compress S := by
      apply Finset.mem_filter.mpr
      refine ⟨hgS, ?_⟩
      intro z hz hzg
      exact hmax z (Finset.mem_filter.mpr ⟨hz, hzg.trans hgf⟩)
    refine ⟨g, hgcomp, ?_⟩
    intro a
    have hm := hmax f hfK
    have hn := congrFun hgf a
    unfold normalized at hn
    omega

theorem compression_profile_injective (S : Family A) :
    Set.InjOn normalized (compress S : Set (A → ℤ)) := by
  classical
  intro f hf g hg hnorm
  have hf' := Finset.mem_filter.mp hf
  have hg' := Finset.mem_filter.mp hg
  have hgf := hf'.2 g hg'.1 hnorm.symm
  have hfg := hg'.2 f hf'.1 hnorm
  funext a
  have hn := congrFun hnorm a
  unfold normalized at hn
  omega

theorem equivalent_optimal {S T : Family A} (h : Equivalent S T) (v : ℤ) :
    Optimal S v ↔ Optimal T v := by
  have one : ∀ {S T : Family A}, Equivalent S T → Optimal S v → Optimal T v := by
    intro S T h hh
    obtain ⟨⟨f, hf, hfv⟩, hbound⟩ := hh
    have bound : ∀ g ∈ T, low g ≤ v := by
      intro g hg
      obtain ⟨f', hf', hgf'⟩ := h.2 g hg
      exact (low_mono hgf').trans (hbound f' hf')
    obtain ⟨g, hg, hfg⟩ := h.1 f hf
    refine ⟨⟨g, hg, ?_⟩, bound⟩
    have hlo := low_mono hfg
    have hhi := bound g hg
    omega
  exact ⟨one h, one (equivalent_symm h)⟩

theorem compress_optimal (S : Family A) (v : ℤ) :
    Optimal (compress S) v ↔ Optimal S v :=
  equivalent_optimal (compress_equivalent S) v

theorem compressed_card_bound (S : Family A) (D : ℕ)
    (hD : ∀ f ∈ S, ∀ a, normalized f a ≤ (D : ℤ)) :
    (compress S).card ≤ (D + 1) ^ Fintype.card A := by
  classical
  let encode : {f // f ∈ compress S} → (A → Fin (D + 1)) := fun f a =>
    ⟨(normalized f.val a).toNat, by
      have hn := normalize_nonneg f.val a
      have hb := hD f.val (compress_subset S f.property) a
      omega⟩
  have hinj : Function.Injective encode := by
    intro f g hfg
    apply Subtype.ext
    apply compression_profile_injective S f.property g.property
    funext a
    have ha := congrArg (fun h : A → Fin (D + 1) => (h a).val) hfg
    change (normalized f.val a).toNat = (normalized g.val a).toNat at ha
    have hf := normalize_nonneg f.val a
    have hg := normalize_nonneg g.val a
    omega
  have hc := Fintype.card_le_of_injective encode hinj
  simpa using hc

end Finite
end
end ProfileDP
