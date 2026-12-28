module
public import KruskalLength.Length

public section
namespace KruskalLength
open Module Submodule
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Module.Finite K V]

private theorem restriction_dimension (S : Submodule K V) (T : V →ₗ[K] W) :
    finrank K (S.map T) + finrank K (S ⊓ LinearMap.ker T : Submodule K V) = finrank K S := by
  have h := (T.domRestrict S).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← S.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h

omit [Module.Finite K V] in
private theorem inside (S : Submodule K V) {n : ℕ} (hn : n ≤ finrank K S) :
    ∃ A : Submodule K V, A ≤ S ∧ finrank K A = n := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank hn
  refine ⟨(span K (Set.range f)).map S.subtype, ?_, ?_⟩
  · rintro _ ⟨a,_,rfl⟩; exact a.property
  · rw [S.finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]

private theorem kernel_with_overlap (S : Submodule K V) {d k : ℕ}
    (h₁ : k ≤ finrank K S) (h₂ : k ≤ d) (h₃ : d - k ≤ finrank K V - finrank K S) :
    ∃ N : Submodule K V, finrank K N = d ∧ finrank K (S ⊓ N : Submodule K V) = k := by
  obtain ⟨C,hC⟩ := S.exists_isCompl
  have hc := Submodule.finrank_add_eq_of_isCompl hC
  obtain ⟨A,hAS,hA⟩ := inside S h₁
  obtain ⟨B,hBC,hB⟩ := inside C (show d - k ≤ finrank K C by omega)
  have hAB := hC.disjoint.mono hAS hBC
  have hi : S ⊓ (A ⊔ B) = A := by
    refine le_antisymm ?_ (le_inf hAS le_sup_left)
    rintro x ⟨hx,hx'⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx'
    have hbS : b ∈ S := by simpa using S.sub_mem hx (hAS ha)
    have hz := Submodule.disjoint_def.mp hC.disjoint b hbS (hBC hb)
    simpa [hz] using ha
  refine ⟨A ⊔ B, ?_, by rw [hi, hA]⟩
  have h := A.finrank_sup_add_finrank_inf_eq B
  rw [hAB.eq_bot, finrank_bot, hA, hB] at h
  omega

theorem compression_spectrum (S : Submodule K V) (W : Type*) [AddCommGroup W] [Module K W]
    [Module.Finite K W] (hM : finrank K W ≤ finrank K V) :
    compressedLengths S W = Set.Icc (finrank K S - (finrank K V - finrank K W))
      (min (finrank K S) (finrank K W)) := by
  ext n
  constructor
  · rintro ⟨T, hT, hn⟩
    have he := hn.unique (length_eq_dimension (S.map T))
    have hdim := restriction_dimension S T
    have hker := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hT, finrank_top] at hker
    have hle := Submodule.finrank_mono (inf_le_right : S ⊓ T.ker ≤ T.ker)
    exact ⟨by omega, le_min (by omega) (he ▸ (S.map T).finrank_le)⟩
  · rintro ⟨hlo,hhi⟩
    have hnS := hhi.trans (min_le_left _ _)
    have hnW := hhi.trans (min_le_right _ _)
    have hSV := S.finrank_le
    obtain ⟨N,hN,hSN⟩ := kernel_with_overlap S
      (d := finrank K V - finrank K W) (k := finrank K S - n)
      (by omega) (by omega) (by omega)
    let e := LinearEquiv.ofFinrankEq (R := K) (V ⧸ N) W (by rw [N.finrank_quotient, hN]; omega)
    let T := e.toLinearMap.comp N.mkQ
    have hker : T.ker = N := by simp [T, LinearMap.ker_comp]
    have hr := restriction_dimension S T
    rw [hker, hSN] at hr
    have hn : finrank K (S.map T) = n := by omega
    exact ⟨T, e.surjective.comp N.mkQ_surjective, hn ▸ length_eq_dimension (S.map T)⟩

end KruskalLength
