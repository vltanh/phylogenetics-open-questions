module

public import BipartitionLift.Model

@[expose] public section

open scoped Classical

namespace BipartitionLift

theorem lift_metric_iff_fibre_bounds {α β : Type} (map : α → β)
    (base : β → β → ℝ) (within : α → α → ℝ)
    (hbase : RealMetric β base) (hwithin : FibreMetric map within) :
    RealMetric α (glued map base within) ↔
      ∀ x y z, map x = map y → map x ≠ map z →
        within x y ≤ 2 * base (map x) (map z) := by
  have hnon {x y} (hxy : map x = map y) : 0 ≤ within x y :=
    (hwithin (map x)).nonnegative ⟨x, rfl⟩ ⟨y, hxy.symm⟩
  constructor
  · intro h x y z hxy hxz
    have hzy : map z ≠ map y := fun he => hxz (hxy.trans he.symm)
    have ht := h.triangle x z y
    simp only [glued, ite_eq_left hxy, ite_eq_right hxz, ite_eq_right hzy] at ht
    rw [← hxy, hbase.symmetric (map z) (map x)] at ht
    linarith
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      unfold glued
      split_ifs with hxy
      · exact hnon hxy
      · exact hbase.nonnegative _ _
    · intro x y
      unfold glued
      split_ifs with hxy
      · exact ((hwithin _).separates ⟨x, rfl⟩ ⟨y, hxy.symm⟩).trans
          ⟨fun h => congrArg Subtype.val h, fun he => Subtype.ext he⟩
      · exact ⟨fun hz => (hxy ((hbase.separates _ _).mp hz)).elim,
          fun h => (hxy (congrArg map h)).elim⟩
    · intro x y
      by_cases hxy : map x = map y
      · simpa only [glued, ite_eq_left hxy, ite_eq_left hxy.symm] using
          (hwithin _).symmetric ⟨x, rfl⟩ ⟨y, hxy.symm⟩
      · simpa only [glued, ite_eq_right hxy, ite_eq_right (Ne.symm hxy)] using hbase.symmetric (map x) (map y)
    · intro x y z
      by_cases hxy : map x = map y <;> by_cases hyz : map y = map z
      · simpa only [glued, ite_eq_left hxy, ite_eq_left hyz, ite_eq_left (hxy.trans hyz)] using
          (hwithin _).triangle ⟨x, rfl⟩ ⟨y, hxy.symm⟩ ⟨z, (hxy.trans hyz).symm⟩
      · have hxz : map x ≠ map z := fun he => hyz (hxy.symm.trans he)
        simp only [glued, ite_eq_right hxz, ite_eq_left hxy, ite_eq_right hyz]
        rw [hxy]
        linarith [hnon hxy]
      · have hxz : map x ≠ map z := fun he => hxy (he.trans hyz.symm)
        simp only [glued, ite_eq_right hxz, ite_eq_right hxy, ite_eq_left hyz]
        rw [← hyz]
        linarith [hnon hyz]
      · by_cases hxz : map x = map z
        · simp only [glued, ite_eq_left hxz, ite_eq_right hxy, ite_eq_right hyz]
          have ht := h x z y hxz hxy
          rw [← hxz, hbase.symmetric (map y) (map x)]
          linarith
        · simpa only [glued, ite_eq_right hxz, ite_eq_right hxy, ite_eq_right hyz] using
            hbase.triangle (map x) (map y) (map z)

end BipartitionLift
