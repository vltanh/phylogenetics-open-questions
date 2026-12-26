module
public import CladeIdeal.Admissible
public import CladeIdeal.Obstruction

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

end CladeIdealChallenge
