module

public import CriticalCensus.SingleHeight

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem independent_limit (d : ℕ) : FixedLatticeLimit d := by
  intro F b H π A V hd hb _ hπ hπ' hp hspan hm
  obtain ⟨S, k, hk, hz, ha, hs⟩ := hspan
  obtain ⟨L, hl⟩ := lattice_frame hk ha
  have hg : gridded F H L := by
    intro n hn i y hy
    exact (hl _).mp ⟨projected y, (hs n hn i).2 ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨B, _, hcells⟩ := spread_cells hb hp hg π
  choose C _ hC using fun h : Set.Icc H (2*H) =>
    height_limit hd hb hp hm hπ hπ' h.property.1 h.property.2 hg hl hz
      (fun i _ hv => (hs h h.property.1 i).1 hv)
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  refine ⟨1 / b, max 1 (max B M), spread L b π, by positivity, ?_, le_max_left _ _,
    hcells _ ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  · rw [div_lt_iff₀ (zero_lt_one.trans hb'), one_mul]
    exact hb'
  intro j h hh hh' xs hx
  let i : Set.Icc H (2*H) := ⟨h, hh, hh'⟩
  obtain ⟨hi, he⟩ := hC i j xs hx
  have hle : C i ≤ max 1 (max B M) :=
    (hM (Set.mem_range_self i)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hres : 0 ≤ residual b π (1 / b) j xs := by
    unfold residual
    positivity
  exact ⟨hi, he.trans (mul_le_mul_of_nonneg_right hle hres)⟩

end CriticalCensus
