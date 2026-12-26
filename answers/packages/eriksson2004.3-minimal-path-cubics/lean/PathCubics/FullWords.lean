import PathCubics.Presentation

namespace PathCubics

@[simp] theorem fullParameterMap_X (K : Type*) [CommRing K] (L : ℕ) (w : Word L) :
    fullParameterMap K L (MvPolynomial.X w) =
      AddMonoidAlgebra.single (wordColumn w) (1 : K) := by
  change AddMonoidAlgebra.mapDomain (wordColumnMap L)
      (AddMonoidAlgebra.single (Finsupp.single w 1) (1 : K)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  simp only [wordColumnMap,Finsupp.liftAddHom_apply_single]
  change AddMonoidAlgebra.single ((1 : ℕ) • wordColumn w) (1 : K) = _
  rw [one_nsmul]

@[simp] theorem parameterMap_C (K : Type*) [CommRing K] (L : ℕ) (r : K) :
    parameterMap K L (MvPolynomial.C r) = AddMonoidAlgebra.single 0 r := by
  change AddMonoidAlgebra.mapDomain (columnMap L) (AddMonoidAlgebra.single 0 r) = _
  rw [AddMonoidAlgebra.mapDomain_single,map_zero]

@[simp] theorem fullParameterMap_C (K : Type*) [CommRing K] (L : ℕ) (r : K) :
    fullParameterMap K L (MvPolynomial.C r) = AddMonoidAlgebra.single 0 r := by
  change AddMonoidAlgebra.mapDomain (wordColumnMap L) (AddMonoidAlgebra.single 0 r) = _
  rw [AddMonoidAlgebra.mapDomain_single,map_zero]

/-- The inclusion of slide symbols into the complete word ring commutes with
its actual, uncollapsed transition-count parameterization. -/
theorem embed_parameterMap (K : Type*) [CommRing K] (L : ℕ)
    (f : MvPolynomial (Atom L) K) :
    fullParameterMap K L (embedAtoms K L f) = parameterMap K L f := by
  have hh : (fullParameterMap K L).comp (embedAtoms K L).toRingHom =
      parameterMap K L := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [embedAtoms,MvPolynomial.rename_C]
    · intro v
      change fullParameterMap K L (embedAtoms K L (MvPolynomial.X v)) =
        parameterMap K L (MvPolynomial.X v)
      simp only [embedAtoms,MvPolynomial.rename_X,fullParameterMap_X,parameterMap_X]
      congr 1
      exact (atomColumn_is_word_counts L v).symm
  exact RingHom.congr_fun hh f

theorem embed_lower (K : Type*) [CommRing K] (L : ℕ)
    {f : MvPolynomial (Atom L) K} (hf : f ∈ LowerRelations K L) :
    embedAtoms K L f ∈ FullLowerRelations K L := by
  constructor
  · rw [embed_parameterMap]
    exact hf.1
  · exact (MvPolynomial.totalDegree_rename_le _ f).trans hf.2

theorem selected_embeds (K : Type*) [CommRing K] (L : ℕ) (c : CubicPart L) :
    SelectedIdeal K L c ≤ Ideal.comap (embedAtoms K L).toRingHom (FullSelectedIdeal K L c) := by
  apply Ideal.span_le.mpr
  intro f hf
  change embedAtoms K L f ∈ FullSelectedIdeal K L c
  rcases hf with hf | ⟨q,rfl⟩
  · exact Ideal.subset_span (Or.inl (embed_lower K L hf))
  · exact Ideal.subset_span (Or.inr ⟨q,rfl⟩)

/-- Unconditional replacement theorem in the full polynomial ring, including
all word variables and all genuine relations of degree at most two. -/
theorem full_selected_ideal_eq (K : Type*) [CommRing K] [Nontrivial K]
    (L : ℕ) (c : CubicPart L) : FullSelectedIdeal K L c = FullPresentedIdeal K L := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro f hf
    rcases hf with hf | ⟨q,rfl⟩
    · exact Ideal.subset_span (Or.inl hf)
    · exact Ideal.subset_span (Or.inr ⟨q,c q,rfl⟩)
  · apply Ideal.span_le.mpr
    intro f hf
    rcases hf with hf | ⟨q,b,rfl⟩
    · exact Ideal.subset_span (Or.inl hf)
    · exact selected_embeds K L c (all_slides_in_selected K L c q b)

/-- The published source theorem is an explicit input to this full-kernel
corollary, rather than an unproved local axiom or an implicit model assumption. -/
theorem full_path_selected_eq_kernel (K : Type*) [CommRing K] [Nontrivial K]
    (L : ℕ) (c : CubicPart L) (hHT : HaraTakemuraSpanning K L) :
    FullSelectedIdeal K L c = RingHom.ker (fullParameterMap K L) := by
  exact (full_selected_ideal_eq K L c).trans hHT.symm

end PathCubics
