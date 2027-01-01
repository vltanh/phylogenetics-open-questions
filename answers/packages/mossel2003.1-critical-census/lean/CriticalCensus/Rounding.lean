module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem rounding {d : ℕ} (L : Frame d) (z : Vec d) :
    ∃ a : Vec d, (∃ k : Fin d → ℤ, L a = realPoint k) ∧ z-a ∈ shape L := by
  let k := fun i => ⌊L z i + 1/2⌋
  refine ⟨L.symm (realPoint k), ⟨k,L.apply_symm_apply _⟩,?_⟩
  change L _ ∈ cube d
  rw [map_sub, L.apply_symm_apply]
  intro i
  simp only [realPoint, k, Pi.sub_apply, Set.mem_Ico]
  exact ⟨by linarith [Int.floor_le (L z i + 1/2)], by linarith [Int.lt_floor_add_one (L z i + 1/2)]⟩

theorem unique_cell {d : ℕ} {L : Frame d} {a b z : Vec d}
    (ha : ∃ k : Fin d → ℤ, L a = realPoint k)
    (hb : ∃ k : Fin d → ℤ, L b = realPoint k)
    (hz : z-a ∈ shape L) (hz' : z-b ∈ shape L) : a = b := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  have uniq {v : Vec d} {r : Fin d → ℤ} (hv : L v = realPoint r) (h : z-v ∈ shape L) :
      (fun i => ⌊L z i + 1/2⌋) = r := by
    funext i
    change L _ ∈ cube d at h
    rw [map_sub, hv] at h
    have hh := h i
    simp only [Pi.sub_apply, realPoint, Set.mem_Ico] at hh
    exact Int.floor_eq_iff.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
  apply L.injective
  rw [hk,hl,← uniq hk hz,← uniq hl hz']

end CriticalCensus
