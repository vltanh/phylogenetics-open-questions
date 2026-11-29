module
public import CladeIdeal.Model

@[expose] public section

namespace CladeIdeal
open MvPolynomial
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem graph_generator_vanishes (i : Fin 9) : normalParam (graphGenerators i) = 0 := by
  fin_cases i <;> simp [normalParam, graphGenerators, monomials] <;> ring

theorem normal_kernel : RingHom.ker normalParam.toRingHom = graphIdeal := by
  apply kernel_eq_of_coordinate_relations normalParam baseSection
  · rw [graphIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact graph_generator_vanishes i
  · let q := Ideal.Quotient.mk graphIdeal
    have hg (i : Fin 9) : q (graphGenerators i) = 0 := by
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    have h0 := hg 0
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    have h4 := hg 4
    have h5 := hg 5
    have h6 := hg 6
    have h7 := hg 7
    have h8 := hg 8
    simp only [graphGenerators, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_sub, map_mul, map_pow, sub_eq_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    intro i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (X i - baseSection (normalParam (X i))) = 0
    fin_cases i <;>
      simp [baseSection, normalParam, monomials, h0, h1, h2, h3, h4, h5, h6, h7, h8] <;> ring

end
end CladeIdeal
