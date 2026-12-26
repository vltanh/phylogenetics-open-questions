module
public import CladeIdeal.Admissible
public import CladeIdeal.Obstruction
public import CladeIdeal.PseudoKernel

/-! The independent Challenge statements, proved without holes. -/
@[expose] public section
namespace CladeIdealChallenge
open CladeIdeal

theorem normal_kernel : RingHom.ker normalParam.toRingHom = graphIdeal := by
  exact CladeIdeal.normal_kernel

theorem full_clade_ideal : RingHom.ker cladeParam.toRingHom = cladeIdeal := by
  exact CladeIdeal.full_clade_ideal

theorem admissible_invariant_iff (f : P25) :
    AdmissibleInvariant f ↔ f ∈ cladeIdeal := by
  exact CladeIdeal.admissible_invariant_iff f

theorem normal_kernel_not_generated_by_quadratics :
    RingHom.ker normalParam.toRingHom ≠ Ideal.span quadraticInvariants := by
  exact CladeIdeal.normal_kernel_not_generated_by_quadratics

theorem clade_kernel_not_generated_by_quadratics :
    RingHom.ker cladeParam.toRingHom ≠ Ideal.span cladeQuadraticInvariants := by
  exact CladeIdeal.clade_kernel_not_generated_by_quadratics

theorem pseudo_inverse_z :
    Pseudo.normalParam Pseudo.zPolynomial = MvPolynomial.X (2 : Fin 3) := by
  exact Pseudo.inverse_z

theorem pseudo_parameter_section :
    Pseudo.cladeParam.comp (Pseudo.coordinateMap.comp Pseudo.parameterSection) =
      AlgHom.id ℚ Pseudo.P3 := by
  exact Pseudo.clade_parameter_section

theorem pseudo_chart_inverse :
    Pseudo.chart.comp Pseudo.unchart = AlgHom.id ℚ Pseudo.P10 ∧
      Pseudo.unchart.comp Pseudo.chart = AlgHom.id ℚ Pseudo.P10 := by
  exact ⟨Pseudo.chart_unchart, Pseudo.unchart_chart⟩

theorem pseudo_graph_kernel :
    RingHom.ker Pseudo.graphParam.toRingHom = Pseudo.graphIdeal := by
  exact Pseudo.graph_kernel

theorem pseudo_normal_kernel :
    RingHom.ker Pseudo.normalParam.toRingHom = Pseudo.normalIdeal := by
  exact Pseudo.normal_kernel

theorem pseudo_full_clade_ideal :
    RingHom.ker Pseudo.cladeParam.toRingHom = Pseudo.cladeIdeal := by
  exact Pseudo.full_clade_ideal

theorem pseudo_admissible_invariant_iff (f : Pseudo.P25) :
    Pseudo.AdmissibleInvariant f ↔ f ∈ Pseudo.cladeIdeal := by
  exact Pseudo.admissible_invariant_iff f

theorem pseudo_full_ideal_prime :
    Pseudo.cladeIdeal.IsPrime := by
  exact Pseudo.full_ideal_prime

end CladeIdealChallenge
