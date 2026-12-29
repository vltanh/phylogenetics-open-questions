module

public import SequenceQuartets.SignalDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {J : Type*}

variable {r : ℝ} {x y z X' Y' Z' : J → ℝ} {P Q R : Prop} {p : J}

private theorem tied (hx : Near r X' x) (hy : Near r Y' y) (he : x = y) :
    Near (2*r) X' Y' := by
  intro i
  subst y
  have hx' := abs_le.mp (hx i)
  have hy' := abs_le.mp (hy i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem far (hx : Near r X' x) (hy : Near r Y' y)
    (hg : ∃ i, 4*r < |x i - y i|) : ¬ Near (2*r) X' Y' := by
  obtain ⟨i, hi⟩ := hg
  intro he
  have hx' := abs_le.mp (hx i)
  have hy' := abs_le.mp (hy i)
  have h' := abs_le.mp (he i)
  exact (not_le.mpr hi) (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem far_rev (hx : Near r X' x) (hy : Near r Y' y)
    (hg : ∃ i, 4*r < |y i - x i|) : ¬ Near (2*r) X' Y' := by
  apply far hx hy
  simpa only [abs_sub_comm] using hg

private theorem ordered (hx : Near r X' x) (hy : Near r Y' y)
    (hg : x p + 4*r < y p) : X' p < Y' p := by
  have hx' := abs_le.mp (hx p)
  have hy' := abs_le.mp (hy p)
  linarith

private theorem weak (hx : Near r X' x) (hy : Near r Y' y)
    (hg : x p ≤ y p) : X' p ≤ Y' p + 2*r := by
  have hx' := abs_le.mp (hx p)
  have hy' := abs_le.mp (hy p)
  linarith

/-- Simultaneous lower and upper supports allow arbitrary near ties. -/
theorem triple_bracket (h : Profile (One none) (Two none p) P Q R x y z)
    (hx : Near r X' x) (hy : Near r Y' y) (hz : Near r Z' z) :
    (required p r X' Y' Z' → P) ∧ (P → possible p r X' Y' Z') := by
  rcases h with ⟨hp, _, _, h⟩ | ⟨_, hp, _, h⟩ | ⟨_, hp, _, h⟩ |
    ⟨hp, _, _, h⟩ | ⟨_, hp, _, h⟩ | ⟨_, hp, _, h⟩
  · exact ⟨fun _ => hp, fun _ => Or.inl (tied hy hz h.1)⟩
  · exact ⟨fun he => (he.2.1 (tied hx hz h.1)).elim, fun he => (hp he).elim⟩
  · exact ⟨fun he => (he.1 (tied hx hy h.1)).elim, fun he => (hp he).elim⟩
  · exact ⟨fun he => (he.2.2.elim (not_lt_of_ge (weak hx hy h.1))
      (not_lt_of_ge (weak hx hz h.2.1))).elim, fun he => (hp he).elim⟩
  · exact ⟨fun _ => hp, fun _ => Or.inr (Or.inl (weak hy hx h.1))⟩
  · exact ⟨fun _ => hp, fun _ => Or.inr (Or.inr (weak hz hx h.1))⟩

/-- Separated profiles give the exact support on the same error event. -/
theorem triple_exact (h : Profile (One (some r)) (Two (some r) p) P Q R x y z)
    (hx : Near r X' x) (hy : Near r Y' y) (hz : Near r Z' z) :
    point p r X' Y' Z' ↔ P := by
  rcases h with ⟨hp, _, _, h⟩ | ⟨_, hp, _, h⟩ | ⟨_, hp, _, h⟩ |
    ⟨hp, _, _, h⟩ | ⟨_, hp, _, h⟩ | ⟨_, hp, _, h⟩
  · exact iff_of_true (Or.inl (tied hy hz h.1)) hp
  · have hg := h.2 r rfl
    rw [h.1] at hg
    exact iff_of_false (fun he => he.elim (far hy hz hg) (fun a => a.2.1 (tied hx hz h.1))) hp
  · have hg := h.2 r rfl
    rw [h.1] at hg
    exact iff_of_false (fun he => he.elim (far_rev hy hz hg) (fun a => a.1 (tied hx hy h.1))) hp
  · obtain ⟨ha, hb, hg⟩ := h.2.2 r rfl
    exact iff_of_false (fun he => he.elim (far hy hz hg) (fun a => a.2.2.elim
      (not_lt.mpr (ordered hx hy ha).le) (not_lt.mpr (ordered hx hz hb).le))) hp
  · obtain ⟨ha, _, hg⟩ := h.2.2 r rfl
    refine iff_of_true ?_ hp
    have hsep : ∃ i, 4*r < |x i - y i| :=
      ⟨p, lt_of_lt_of_le (by linarith : 4*r < x p - y p) (le_abs_self _)⟩
    exact Or.inr ⟨far hx hy hsep, far hx hz hg, Or.inl (ordered hy hx ha)⟩
  · obtain ⟨ha, _, hg⟩ := h.2.2 r rfl
    refine iff_of_true ?_ hp
    have hsep : ∃ i, 4*r < |x i - z i| :=
      ⟨p, lt_of_lt_of_le (by linarith : 4*r < x p - z p) (le_abs_self _)⟩
    exact Or.inr ⟨far hx hy hg, far hx hz hsep, Or.inr (ordered hz hx ha)⟩

end SequenceQuartets
