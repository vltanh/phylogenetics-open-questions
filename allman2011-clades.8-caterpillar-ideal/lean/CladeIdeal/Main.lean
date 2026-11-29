module
public import CladeIdeal.Normal

@[expose] public section

namespace CladeIdeal
open MvPolynomial
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The affine equations cutting out the clade-coordinate subspace. -/
def linearResiduals (i : Fin 25) : P25 :=
  X i - coordinateMap (linearMap (X i))

/-- Complete generators in the original 25 clade coordinates. -/
def cladeIdeal : Ideal P25 := Ideal.span
  (Set.range linearResiduals ∪ Set.range (fun i => coordinateMap (graphGenerators i)))

theorem clade_coordinate_param : cladeParam.comp coordinateMap = normalParam := by
  rw [cladeParam_factor, AlgHom.comp_assoc, coordinate_section]
  rfl

/-- The full ideal: every polynomial invariant follows from the displayed affine
relations and the five quadratic and four cubic graph relations. -/
theorem full_clade_ideal : RingHom.ker cladeParam.toRingHom = cladeIdeal := by
  have hparam (f : P12) : cladeParam (coordinateMap f) = normalParam f :=
    DFunLike.congr_fun clade_coordinate_param f
  have hfactor (f : P25) : cladeParam f = normalParam (linearMap f) :=
    DFunLike.congr_fun cladeParam_factor f
  apply le_antisymm
  · intro f hf
    have hlin (p : P25) : p - coordinateMap (linearMap p) ∈ cladeIdeal := by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
          simpa only [map_add, add_sub_add_comm] using cladeIdeal.add_mem hp hq
      | mul_X p i hp =>
          have hi : X i - coordinateMap (linearMap (X i)) ∈ cladeIdeal :=
            Ideal.subset_span (Or.inl ⟨i, rfl⟩)
          have h₁ := cladeIdeal.mul_mem_right (X i) hp
          have h₂ := cladeIdeal.mul_mem_left (coordinateMap (linearMap p)) hi
          convert cladeIdeal.add_mem h₁ h₂ using 1 <;> simp only [map_mul] <;> ring
    have hmap : graphIdeal ≤ Ideal.comap coordinateMap.toRingHom cladeIdeal := by
      rw [graphIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have hg : linearMap f ∈ graphIdeal := by
      rw [← normal_kernel]
      change normalParam (linearMap f) = 0
      rw [← hfactor]
      exact hf
    have hm : coordinateMap (linearMap f) ∈ cladeIdeal := hmap hg
    have hsum := cladeIdeal.add_mem (hlin f) hm
    simpa using hsum
  · rw [cladeIdeal, Ideal.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change cladeParam (linearResiduals i) = 0
      simp only [linearResiduals, map_sub, hparam, ← hfactor, sub_self]
    · change cladeParam (coordinateMap (graphGenerators i)) = 0
      rw [hparam]
      exact graph_generator_vanishes i

end
end CladeIdeal
