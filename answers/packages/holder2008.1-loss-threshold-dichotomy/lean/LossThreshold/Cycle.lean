import LossThreshold.CycleDefs
import LossThreshold.Dilution

namespace LossThreshold
open Dilution

theorem cyclicOffset_lt {q j x : ℕ} (hj : j<q) (hx : x<q) :
    cyclicOffset q j x < q := by
  unfold cyclicOffset
  split_ifs <;> omega

/-- For a fixed color, taking its difference from the rotation is an involution. -/
theorem cyclicOffset_involution {q j x : ℕ} (hj : j<q) (hx : x<q) :
    cyclicOffset q (cyclicOffset q j x) x = j := by
  simp only [cyclicOffset]
  split_ifs <;> omega

theorem oddResidues_card (ell : ℕ) : (oddResidues ell).card = ell := by
  have heq : oddResidues ell = (Finset.range ell).image (fun i => 2*i+1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hx
      have hb := Finset.mem_range.mp hr
      apply Finset.mem_image.mpr
      refine ⟨x/2, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have hb := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have hinj : Function.Injective (fun i : ℕ => 2*i+1) := by
    intro a b h
    change 2 * a + 1 = 2 * b + 1 at h
    omega
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Every color lies in exactly ell of the 2ell+1 explicitly listed rotations. -/
theorem rotationIndices_card (ell color : ℕ) (hc : color < 2*ell+1) :
    (rotationIndices ell color).card = ell := by
  let q := 2*ell+1
  let f := fun j => cyclicOffset q j color
  have hinj : Set.InjOn f (rotationIndices ell color) := by
    intro a ha b hb heq
    have ha' : a<q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b<q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hia := cyclicOffset_involution ha' hc
    have hib := cyclicOffset_involution hb' hc
    change cyclicOffset q (f a) color = a at hia
    change cyclicOffset q (f b) color = b at hib
    rw [heq] at hia
    exact hia.symm.trans hib
  have heq : (rotationIndices ell color).image f = oddResidues ell := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (cyclicOffset_lt (Finset.mem_range.mp hr) hc),ho⟩
    · intro hx
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hx
      have hx' : x<q := Finset.mem_range.mp hr
      have hfx : f x<q := cyclicOffset_lt hx' hc
      have hff : f (f x)=x := cyclicOffset_involution hx' hc
      apply Finset.mem_image.mpr
      refine ⟨f x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfx, ?_⟩,hff⟩
      change f (f x)%2=1
      simpa [hff] using ho
  calc
    (rotationIndices ell color).card = ((rotationIndices ell color).image f).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ = (oddResidues ell).card := congrArg Finset.card heq
    _ = ell := oddResidues_card ell

theorem rotation_preserves_adjacency {q j x y : ℕ}
    (hj : j<q) (hx : x<q) (hy : y<q) (he : cycleAdjacent q x y) :
    cycleAdjacent q (cyclicOffset q j x) (cyclicOffset q j y) := by
  unfold cycleAdjacent at *
  rcases he with he | he | he | he <;>
    simp only [cyclicOffset] <;> split_ifs <;> omega

theorem odd_colors_independent {q x y : ℕ}
    (hx : x%2=1) (hy : y%2=1) : ¬cycleAdjacent q x y := by
  unfold cycleAdjacent
  omega

theorem offset_predecessor {q j x : ℕ} (hj : j<q) (hx : x<q) :
    cyclicOffset q j (cyclicPredecessor q x) =
      if cyclicOffset q j x = 0 then q-1 else cyclicOffset q j x-1 := by
  simp only [cyclicOffset,cyclicPredecessor]
  split_ifs <;> omega

theorem offset_successor {q j x : ℕ} (hj : j<q) (hx : x<q) :
    cyclicOffset q j (cycleSuccessor q x) =
      if cyclicOffset q j x+1=q then 0 else cyclicOffset q j x+1 := by
  simp only [cyclicOffset,cycleSuccessor]
  split_ifs <;> omega

/-- Every unselected color has a selected predecessor or successor. -/
theorem rotated_cycle_dominates (ell j x : ℕ) (hl : 0<ell)
    (hj : j<2*ell+1) (hx : x<2*ell+1)
    (hout : cyclicOffset (2*ell+1) j x%2 ≠ 1) :
    cyclicOffset (2*ell+1) j (cyclicPredecessor (2*ell+1) x)%2=1 ∨
      cyclicOffset (2*ell+1) j (cycleSuccessor (2*ell+1) x)%2=1 := by
  by_cases hz : cyclicOffset (2*ell+1) j x=0
  · right
    rw [offset_successor hj hx]
    simp [hz, show ell ≠ 0 by omega]
  · left
    rw [offset_predecessor hj hx]
    simp only [hz,if_false]
    omega

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cycle_cover_independent (G : SimpleGraph V) (color : V → ℕ)
    (ell j : ℕ) (hj : j<2*ell+1) (hc : ∀ v, color v<2*ell+1)
    (hmap : ∀ v w, G.Adj v w → cycleAdjacent (2*ell+1) (color v) (color w)) :
    Independent G (coverState color ell j) := by
  intro v hv w hw hne he
  have hv' := (Finset.mem_filter.mp hv).2
  have hw' := (Finset.mem_filter.mp hw).2
  exact odd_colors_independent hv' hw'
    (rotation_preserves_adjacency hj (hc v) (hc w) (hmap v w he))

theorem cycle_cover_dominating (G : SimpleGraph V) (color : V → ℕ)
    (ell j : ℕ) (hl : 0<ell) (hj : j<2*ell+1) (hc : ∀ v, color v<2*ell+1)
    (hp : ∀ v, ∃ w, G.Adj v w ∧ color w=cyclicPredecessor (2*ell+1) (color v))
    (hs : ∀ v, ∃ w, G.Adj v w ∧ color w=cycleSuccessor (2*ell+1) (color v)) :
    ∀ v, v ∉ coverState color ell j → ∃ w ∈ coverState color ell j, G.Adj v w := by
  intro v hv
  have hout : cyclicOffset (2*ell+1) j (color v)%2 ≠ 1 := by
    intro h
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rcases rotated_cycle_dominates ell j (color v) hl hj (hc v) hout with h | h
  · obtain ⟨w,he,hw⟩ := hp v
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
    simpa [hw] using h
  · obtain ⟨w,he,hw⟩ := hs v
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
    simpa [hw] using h

theorem cycle_cover_regular (color : V → ℕ) (ell : ℕ)
    (hc : ∀ v, color v<2*ell+1) (v : V) :
    ((Finset.range (2*ell+1)).filter fun j => v ∈ coverState color ell j).card=ell := by
  have heq : (Finset.range (2*ell+1)).filter (fun j => v ∈ coverState color ell j) =
      rotationIndices ell (color v) := by
    ext j
    simp [coverState,rotationIndices]
  rw [heq]
  exact rotationIndices_card ell (color v) (hc v)

end LossThreshold
