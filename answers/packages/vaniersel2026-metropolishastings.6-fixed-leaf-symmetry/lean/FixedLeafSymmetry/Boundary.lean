module

public import FixedLeafSymmetry.Swap

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

namespace Swap

variable (s : Swap G) {x y z : G.V}

def Fix (x : G.V) : Prop := s.f x = x

@[simp] theorem fix_f (x) : s.Fix (s.f x) ↔ s.Fix x := s.f.injective.eq_iff

def joins (x y : G.V) : Prop := 0 < G.w x y ∨ 0 < G.w y x

theorem joins_symm : joins x y → joins y x := Or.symm

def Rim (x : G.V) : Prop := s.Fix x ∧ ∃ y, ¬s.Fix y ∧ joins x y

theorem fork (hx : s.Fix x) (hy : ¬s.Fix y) (h : 0 < G.w x y) :
    G.K x = .tree ∧ (∀ z, G.w x z = point y z + point (s.f y) z) := by
  have he := s.arc x y
  rw [show s.f x = x from hx] at he
  obtain ⟨hs, hw⟩ := pair_shape (G.row_le x) h (show 0 < G.w x (s.f y) by omega) (Ne.symm hy)
  rw [G.row] at hs
  exact ⟨by cases hk : G.K x <;> simp [hk, Kind.out] at hs ⊢, hw⟩

theorem seam (hx : s.Fix x) (hy : ¬s.Fix y) (h : 0 < G.w y x) :
    G.K x = .ret ∧ (∀ z, G.w z x = point y z + point (s.f y) z) := by
  have he := s.arc y x
  rw [show s.f x = x from hx] at he
  obtain ⟨hs, hw⟩ := pair_shape (G.col_le x) h (show 0 < G.w (s.f y) x by omega) (Ne.symm hy)
  rw [G.col] at hs
  exact ⟨by cases hk : G.K x <;> simp [hk, Kind.inn] at hs ⊢, hw⟩

theorem rim_kind (hr : s.Rim x) : G.K x = .tree ∨ G.K x = .ret := by
  obtain ⟨hx, y, hy, h | h⟩ := hr
  · exact .inl (s.fork hx hy h).1
  · exact .inr (s.seam hx hy h).1

theorem neighbor_pair (hx : s.Fix x) (hy : ¬ s.Fix y) (hz : ¬s.Fix z)
    (h : joins x y) (g : joins x z) : z = y ∨ z = s.f y := by
  rcases h with h | h <;> rcases g with g | g
  · rw [(s.fork hx hy h).2] at g
    by_contra! ne
    simp [point_ne ne.1.symm, point_ne ne.2.symm] at g
  · have := (s.fork hx hy h).1.symm.trans (s.seam hx hz g).1
    contradiction
  · have := (s.seam hx hy h).1.symm.trans (s.fork hx hz g).1
    contradiction
  · rw [(s.seam hx hy h).2] at g
    by_contra! ne
    simp [point_ne ne.1.symm, point_ne ne.2.symm] at g

/-- Choose one of the vertices in an orbit by a finite numbering. -/
def pick (x : G.V) :=
  if Fintype.equivFin G.V x ≤ Fintype.equivFin G.V (s.f x) then x else s.f x

theorem pick_or (x) : s.pick x = x ∨ s.pick x = s.f x := by unfold pick; split <;> simp

@[simp] theorem pick_f (x) : s.pick (s.f x) = s.pick x := by
  unfold pick
  rw [s.twice]
  split_ifs with h k k
  · exact (Fintype.equivFin G.V).injective (le_antisymm h k)
  · rfl
  · rfl
  · exact (k (le_of_not_ge h)).elim

@[simp] theorem pick_pick (x) : s.pick (s.pick x) = s.pick x := by
  rcases s.pick_or x with h|h <;> simp [h]

@[simp] theorem fix_pick (x) : s.Fix (s.pick x) ↔ s.Fix x := by
  rcases s.pick_or x with h|h <;> simp [h]

/-- Boundary vertices collapse into the paired orbit to which they are incident. -/
def center (x : G.V) :=
  if hr : s.Rim x then s.pick hr.2.choose else s.pick x

theorem center_moved (hx : ¬s.Fix x) : s.center x = s.pick x :=
  dite_eq_right (fun hr => hx hr.1)

theorem center_rim (hx : s.Fix x) (hy : ¬s.Fix y) (h : joins x y) :
    s.center x = s.pick y := by
  have hr : s.Rim x := ⟨hx, y, hy, h⟩
  rw [center, dite_eq_left hr]
  obtain ⟨hz, g⟩ := hr.2.choose_spec
  rcases s.neighbor_pair hx hy hz h g with hs|hs <;> rw [hs]; simp

theorem center_fixed (hx : s.Fix x) (hn : ¬s.Rim x) : s.center x = x := by
  rw [center, dite_eq_right hn, pick, show s.f x = x from hx]
  simp

@[simp] theorem center_f (x) : s.center (s.f x) = s.center x := by
  by_cases hx : s.Fix x
  · rw [show s.f x = x from hx]
  rw [s.center_moved (by simp [hx]), s.center_moved hx, s.pick_f]

@[simp] theorem fix_center (x) : s.Fix (s.center x) ↔ s.Fix x ∧ ¬s.Rim x := by
  by_cases hx : s.Fix x
  · by_cases hr : s.Rim x
    · obtain ⟨y, hy, h⟩ := hr.2
      simp [s.center_rim hx hy h, hy, hr]
    simp [s.center_fixed hx hr, hr]
  simp [s.center_moved hx, hx]

@[simp] theorem center_center (x) : s.center (s.center x) = s.center x := by
  by_cases hx : s.Fix x
  · by_cases hr : s.Rim x
    · obtain ⟨y, hy, h⟩ := hr.2
      rw [s.center_rim hx hy h, s.center_moved (by simpa using hy), s.pick_pick]
    rw [s.center_fixed hx hr]
    exact s.center_fixed hx hr
  rw [s.center_moved hx, s.center_moved (by simpa using hx), s.pick_pick]

def Base := {x // s.center x = x}

instance : Fintype s.Base := inferInstanceAs (Fintype {x // s.center x = x})

def π (x : G.V) : s.Base := ⟨s.center x, s.center_center x⟩

@[simp] theorem π_f (x) : s.π (s.f x) = s.π x := Subtype.ext (s.center_f x)
@[simp] theorem π_val (u : s.Base) : s.π u.val = u := Subtype.ext u.property

theorem π_moved (hx : ¬s.Fix x) : (s.π x).val = x ∨ (s.π x).val = s.f x := by
  change s.center x = x ∨ s.center x = s.f x
  rw [s.center_moved hx]
  exact s.pick_or x

theorem π_moved' (hx : ¬s.Fix x) : ¬s.Fix (s.π x).val := fun hf =>
  hx ((s.fix_center x).mp hf).1

theorem π_rim (hx : s.Fix x) (hy : ¬s.Fix y) (h : joins x y) :
    s.π x = s.π y := Subtype.ext ((s.center_rim hx hy h).trans (s.center_moved hy).symm)

theorem π_pair {u : s.Base} (hx : ¬s.Fix x) (he : s.π x = u) :
    x = u.val ∨ x = s.f u.val := by
  subst u
  rcases s.π_moved hx with h|h
  · exact Or.inl h.symm
  exact Or.inr (by rw [h, s.twice])

theorem π_fixed {u : s.Base} (hu : s.Fix u.val) (he : s.π x = u) : x = u.val := by
  subst u
  have t := (s.fix_center x).mp hu
  exact (s.center_fixed t.1 t.2).symm

theorem π_hit {u : s.Base} (hu : ¬s.Fix u.val) (hx : s.Fix x) :
    s.π x = u ↔ joins x u.val := by
  refine ⟨fun he => ?_, fun h => (s.π_rim hx hu h).trans (s.π_val u)⟩
  have hr : s.Rim x := by
    by_contra hn
    have hv : (s.π x).val = x := s.center_fixed hx hn
    exact hu (by rw [← he, hv]; exact hx)
  obtain ⟨y, hy, h⟩ := hr.2
  rcases s.π_pair hy ((s.π_rim hx hy h).symm.trans he) with e|e
  · rwa [← e]
  subst y
  unfold joins at *
  have h₁ := s.arc x u.val
  have h₂ := s.arc u.val x
  rw [show s.f x = x from hx] at h₁ h₂
  rwa [h₁, h₂] at h

end Swap

end Net

end
end FixedLeafSymmetry
