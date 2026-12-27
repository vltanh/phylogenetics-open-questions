module
public import CladeIdeal.PseudoModel
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Complete ordinary ideals; there is no saturation, localization, or genericity premise. -/
@[expose] public section
namespace CladeIdeal.Pseudo
open MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem graph_generator_vanishes (i : Fin 7) : graphParam (graphGenerators i) = 0 := by
  fin_cases i <;> simp [graphParam, graphGenerators, graphCoordinates] <;>
    change (_ : MvPolynomial (Fin 3) ℚ) = _ <;> polynomial

/-- Seven equations generate the graph ideal after replacing coordinate g by z. -/
theorem graph_kernel : RingHom.ker graphParam.toRingHom = graphIdeal := by
  apply CladeIdeal.kernel_eq_of_coordinate_relations graphParam graphSection
  · rw [graphIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact graph_generator_vanishes i
  · have hg (j : Fin 7) : graphGenerators j ∈ graphIdeal :=
      Ideal.subset_span ⟨j, rfl⟩
    intro i
    fin_cases i
    · convert graphIdeal.zero_mem using 1 <;>
        simp [graphSection, graphParam, graphCoordinates] <;> polynomial
    · convert graphIdeal.zero_mem using 1 <;>
        simp [graphSection, graphParam, graphCoordinates] <;> polynomial
    · convert hg 0 using 1 <;>
        simp [graphSection, graphParam, graphCoordinates, graphGenerators] <;> polynomial
    · convert hg 1 using 1 <;>
        simp [graphSection, graphParam, graphCoordinates, graphGenerators] <;> polynomial
    · convert graphIdeal.add_mem (hg 2) (graphIdeal.mul_mem_right (X 6) (hg 1)) using 1 <;>
        simp [graphSection, graphParam, graphCoordinates, graphGenerators] <;> polynomial
    · convert hg 3 using 1 <;>
        simp [graphSection, graphParam, graphCoordinates, graphGenerators] <;> polynomial
    · convert graphIdeal.zero_mem using 1 <;>
        simp [graphSection, graphParam, graphCoordinates] <;> polynomial
    · convert hg 4 using 1 <;>
        simp [graphSection, graphParam, graphCoordinates, graphGenerators] <;> polynomial
    · convert hg 5 using 1 <;>
        simp [graphSection, graphParam, graphCoordinates, graphGenerators] <;> polynomial
    · have hlast := graphIdeal.add_mem (hg 6)
        (graphIdeal.add_mem (graphIdeal.mul_mem_right (X 8) (hg 4))
          (graphIdeal.mul_mem_right
            (C (1 / 2 : ℚ) * (X 0 + X 1 + 3 * X 6) * (X 6)^3) (hg 5)))
      convert hlast using 1 <;>
        simp [graphSection, graphParam, graphCoordinates, graphGenerators] <;> polynomial

/-- Pulling back the seven graph equations by the polynomial chart gives the full kernel. -/
theorem normal_kernel : RingHom.ker normalParam.toRingHom = normalIdeal := by
  have hchart (p : P10) : normalParam (chart p) = graphParam p :=
    DFunLike.congr_fun normalParam_chart p
  have hundo (p : P10) : chart (unchart p) = p :=
    DFunLike.congr_fun chart_unchart p
  apply le_antisymm
  · intro f hf
    have hm : graphIdeal ≤ Ideal.comap chart.toRingHom normalIdeal := by
      rw [graphIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨i, rfl⟩
    have huf : unchart f ∈ graphIdeal := by
      rw [← graph_kernel]
      change graphParam (unchart f) = 0
      rw [← hchart, hundo]
      exact hf
    have hi : chart (unchart f) ∈ normalIdeal := hm huf
    simpa only [hundo] using hi
  · rw [normalIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change normalParam (chart (graphGenerators i)) = 0
    rw [hchart]
    exact graph_generator_vanishes i

/-- The complete pseudocaterpillar ideal in the original clade probabilities. -/
theorem full_clade_ideal : RingHom.ker cladeParam.toRingHom = cladeIdeal := by
  have hparam (f : P10) : cladeParam (coordinateMap f) = normalParam f :=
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
    have hmap : normalIdeal ≤ Ideal.comap coordinateMap.toRingHom cladeIdeal := by
      rw [normalIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have hg : linearMap f ∈ normalIdeal := by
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
    · change cladeParam (coordinateMap (normalGenerators i)) = 0
      rw [hparam]
      change normalParam (chart (graphGenerators i)) = 0
      have hh := DFunLike.congr_fun normalParam_chart (graphGenerators i)
      change normalParam (chart (graphGenerators i)) = graphParam (graphGenerators i) at hh
      rw [hh]
      exact graph_generator_vanishes i

theorem admissible_invariant_iff (f : P25) :
    AdmissibleInvariant f ↔ f ∈ cladeIdeal := by
  rw [← full_clade_ideal]
  change AdmissibleInvariant f ↔ cladeParam f = 0
  constructor
  · intro h
    apply MvPolynomial.funext_set (fun _ : Fin 3 => Set.Ioo (0 : ℚ) 1)
      (fun _ => Set.Ioo_infinite (by norm_num))
    intro t ht
    simpa using h t (fun i => ht i (Set.mem_univ i))
  · intro h t _
    simp [h]

/-- No embedded or extraneous algebraic components are introduced by the seven equations. -/
theorem full_ideal_prime : cladeIdeal.IsPrime := by
  rw [← full_clade_ideal]
  exact RingHom.ker_isPrime cladeParam.toRingHom

end
end CladeIdeal.Pseudo
