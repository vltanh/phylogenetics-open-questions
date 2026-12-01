module
public import CladeIdeal.Defs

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

end CladeIdealChallenge
