import YoungMixtures.PatternBasis
import YoungMixtures.Positive

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures

variable {B C I K : Type} [Fintype B] [Nonempty B] [Fintype C]
  [Fintype I] [Nonempty I] [Field K] [CharZero K]

/-- Exact answer for every Young subgroup, over every characteristic-zero field. -/
theorem young_mixtureSpan_eq_fixedSpace (color : B → C) :
    mixtureSpan (I := I) (K := K) (youngGroup color) = fixedSpace (youngGroup color) := by
  apply le_antisymm (mixtureSpan_le_fixedSpace _)
  exact fixedSpace_le_of_flags_mem color _ (flags_mem_mixtureSpan color)

theorem flags_mem_positiveSpan (color : B → C) (p : Pattern (I := I) color) :
    flag (K := ℝ) color p ∈ positiveSpan (youngGroup color) := by
  obtain ⟨w,hw⟩ := p.property
  have hp : pattern color w = p := Subtype.ext hw
  subst p
  have h := (flagModel (K := ℝ) color w).nonnegative_mem_positiveSpan
    (flagModel_nonnegative color w)
  rw [flagModel_spectrum] at h
  have hh := (positiveSpan (I := I) (youngGroup color)).smul_mem (flagScale color w)⁻¹ h
  simpa only [smul_smul, inv_mul_cancel₀ (flagScale_ne_zero (K := ℝ) color w), one_smul] using hh

/-- Even strictly positive stochastic parameters generate the entire invariant space. -/
theorem young_positiveSpan_eq_fixedSpace (color : B → C) :
    positiveSpan (I := I) (youngGroup color) = fixedSpace (youngGroup color) := by
  apply le_antisymm (positiveSpan_le_fixedSpace _)
  exact fixedSpace_le_of_flags_mem color _ (flags_mem_positiveSpan color)

/-- Complete linear characterization by color and equality pattern. -/
theorem mixtureSpan_membership (color : B → C) (f : Tensor B I K) :
    f ∈ mixtureSpan (youngGroup color) ↔
      ∀ x y, pattern color x = pattern color y → f x = f y := by
  rw [young_mixtureSpan_eq_fixedSpace]
  exact invariant_iff_pattern_constant color f

def patternRepresentative (color : B → C) (p : Pattern (I := I) color) : I → B :=
  Classical.choose (pattern_surjective color p)

@[simp] theorem patternRepresentative_pattern (color : B → C) (p : Pattern (I := I) color) :
    pattern color (patternRepresentative color p) = p :=
  Classical.choose_spec (pattern_surjective color p)

/-- A coordinate is assigned independently to each realizable colored partition. -/
def patternCoordinates (color : B → C) :
    (Pattern (I := I) color → K) ≃ₗ[K] fixedSpace (I := I) (K := K) (youngGroup color) where
  toFun a := ⟨fun x => a (pattern color x),by
    intro g hg x
    exact congrArg a (pattern_young_action color g hg x)⟩
  invFun f p := f.val (patternRepresentative color p)
  left_inv a := by funext p; simp
  right_inv f := by
    apply Subtype.ext
    funext x
    exact (invariant_iff_pattern_constant color f.val).mp f.property _ _
      (patternRepresentative_pattern color _)
  map_add' a b := rfl
  map_smul' c a := rfl

/-- Exact dimension, including state blocks smaller than the number of leaves. -/
theorem young_mixture_dimension (color : B → C) :
    Module.finrank K (mixtureSpan (I := I) (K := K) (youngGroup color)) =
      Fintype.card (Pattern (I := I) color) := by
  rw [young_mixtureSpan_eq_fixedSpace]
  rw [← (patternCoordinates (K := K) color).finrank_eq]
  exact Module.finrank_fintype_fun_eq_card _

theorem young_positive_dimension (color : B → C) :
    Module.finrank ℝ (positiveSpan (I := I) (youngGroup color)) =
      Fintype.card (Pattern (I := I) color) := by
  rw [young_positiveSpan_eq_fixedSpace]
  rw [← (patternCoordinates (K := ℝ) color).finrank_eq]
  exact Module.finrank_fintype_fun_eq_card _

theorem threeOne_mixtureSpan :
    mixtureSpan (I := I) (K := K) (youngGroup threeOneColor) =
      fixedSpace (youngGroup threeOneColor) :=
  young_mixtureSpan_eq_fixedSpace threeOneColor

theorem twoTwo_mixtureSpan :
    mixtureSpan (I := I) (K := K) (youngGroup twoTwoColor) =
      fixedSpace (youngGroup twoTwoColor) :=
  young_mixtureSpan_eq_fixedSpace twoTwoColor

/-- Quantitative positive replacement of any normalized nonnegative tree model. -/
theorem positive_model_representation {G : Subgroup (Equiv.Perm B)}
    (M : Model B I ℝ G) (hM : M.Nonnegative) :
    ∃ (N : ℕ), N ≤ 2 * Fintype.card I ∧
      ∃ (a : Fin N → ℝ) (P : Fin N → Model B I ℝ G),
        (∀ i, (P i).tree = M.tree) ∧ (∀ i, (P i).Positive) ∧
          M.spectrum = ∑ i, a i • (P i).spectrum := by
  refine ⟨M.tree.edgeCount + 2,M.positive_interpolation_size,
    interpolationWeight _,fun i => M.smooth (interpolationNode _ i),?_,?_,?_⟩
  · intro i; rfl
  · intro i
    exact M.smooth_positive hM (interpolationNode_bounds _ i).1
      (interpolationNode_bounds _ i).2
  · exact M.positive_interpolation

end YoungMixtures
