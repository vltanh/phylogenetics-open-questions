module
public import CladeIdeal.Defs
public import CladeIdeal.PseudoDefs

/-! Independent proof challenge over the shared definition-only model contract.
No module containing a proof of any requested theorem is imported here. -/
@[expose] public section
namespace CladeIdealChallenge
open CladeIdeal

theorem normal_kernel : RingHom.ker normalParam.toRingHom = graphIdeal := by
  sorry

theorem full_clade_ideal : RingHom.ker cladeParam.toRingHom = cladeIdeal := by
  sorry

theorem admissible_invariant_iff (f : P25) :
    AdmissibleInvariant f ↔ f ∈ cladeIdeal := by
  sorry

theorem normal_kernel_not_generated_by_quadratics :
    RingHom.ker normalParam.toRingHom ≠ Ideal.span quadraticInvariants := by
  sorry

theorem clade_kernel_not_generated_by_quadratics :
    RingHom.ker cladeParam.toRingHom ≠ Ideal.span cladeQuadraticInvariants := by
  sorry

theorem pseudo_inverse_z :
    Pseudo.normalParam Pseudo.zPolynomial = MvPolynomial.X (2 : Fin 3) := by
  sorry

theorem pseudo_parameter_section :
    Pseudo.cladeParam.comp (Pseudo.coordinateMap.comp Pseudo.parameterSection) =
      AlgHom.id ℚ Pseudo.P3 := by
  sorry

theorem pseudo_chart_inverse :
    Pseudo.chart.comp Pseudo.unchart = AlgHom.id ℚ Pseudo.P10 ∧
      Pseudo.unchart.comp Pseudo.chart = AlgHom.id ℚ Pseudo.P10 := by
  sorry

theorem pseudo_graph_kernel :
    RingHom.ker Pseudo.graphParam.toRingHom = Pseudo.graphIdeal := by
  sorry

theorem pseudo_normal_kernel :
    RingHom.ker Pseudo.normalParam.toRingHom = Pseudo.normalIdeal := by
  sorry

theorem pseudo_full_clade_ideal :
    RingHom.ker Pseudo.cladeParam.toRingHom = Pseudo.cladeIdeal := by
  sorry

theorem pseudo_admissible_invariant_iff (f : Pseudo.P25) :
    Pseudo.AdmissibleInvariant f ↔ f ∈ Pseudo.cladeIdeal := by
  sorry

theorem pseudo_full_ideal_prime :
    Pseudo.cladeIdeal.IsPrime := by
  sorry

end CladeIdealChallenge
