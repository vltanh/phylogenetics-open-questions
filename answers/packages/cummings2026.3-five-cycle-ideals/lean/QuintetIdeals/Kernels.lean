module

public import QuintetIdeals.Reverse0
public import QuintetIdeals.Reverse4
public import QuintetIdeals.Reverse5

@[expose] public noncomputable section

namespace QuintetIdeals

theorem pendant_root_reduced_kernel :
    isFullReducedIdeal model0 numerator0 := by
  apply full_of_chart model0 numerator0 H0 chart04 inverse04 3 factor0 chart0_eq model0_s
  · rw [factor_map0, RingHom.comp_apply, chart0_eq, map_mul, vanish0, mul_zero]
  intro p hp
  rw [factor_map0, RingHom.comp_apply] at hp
  exact dvd0 _ hp

theorem hybrid_arc_root_reduced_kernel :
    isFullReducedIdeal model4 numerator4 := by
  apply full_of_chart model4 numerator4 H4 chart04 inverse04 7 factor4 chart4_eq model4_s
  · rw [factor_map4, RingHom.comp_apply, chart4_eq, map_mul, vanish4, mul_zero]
  intro p hp
  rw [factor_map4, RingHom.comp_apply] at hp
  exact dvd4 _ hp

theorem next_arc_root_reduced_kernel :
    isFullReducedIdeal model5 numerator5 := by
  apply full_of_chart model5 numerator5 H5 chart5 inverse5 4 factor5 chart5_eq model5_s
  · rw [factor_map5, RingHom.comp_apply, chart5_eq, map_mul, vanish5, mul_zero]
  intro p hp
  rw [factor_map5, RingHom.comp_apply] at hp
  exact dvd5 _ hp

end QuintetIdeals
