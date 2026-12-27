module

public import CoopMinimumFaces.Cycle

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type} {M : CombinatorialMap D} {x y : D}

def tab {α : Type} [Finite α] (s : Set α) : Finset α := s.toFinite.toFinset

@[simp] theorem mem_tab {α : Type} [Finite α] {s : Set α} {a : α} : a ∈ tab s ↔ a ∈ s :=
  Set.Finite.mem_toFinset _

@[simp] theorem card_tab {α : Type} [Finite α] (s : Set α) : (tab s).card = s.ncard :=
  s.ncard_eq_toFinset_card.symm

theorem image_size {A B C : Type} {s : Set A} {f : A → B} {g : A → C}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (f '' s).ncard = (g '' s).ncard := by
  choose u hu eu using (show ∀ b ∈ f '' s, ∃ a ∈ s, f a = b from fun _ h => h)
  refine Set.ncard_congr (fun b hb => g (u b hb)) (fun b hb => ⟨_, hu b hb, rfl⟩) ?_ ?_
  · intro b c hb hc e
    exact (eu b hb).symm.trans (((h _ (hu b hb) _ (hu c hc)).mpr e).trans (eu c hc))
  · rintro _ ⟨a, ha, rfl⟩
    have ha' : f a ∈ f '' s := ⟨a, ha, rfl⟩
    exact ⟨_, ha', (h _ (hu _ ha') a ha).mp (eu _ ha')⟩

def vertex (M : CombinatorialMap D) (x : D) : Set D := {y | M.SameVertex x y}
def edge (M : CombinatorialMap D) (x : D) : Set D := {x, M.rev x}
def region (M : CombinatorialMap D) (x : D) : Set D := {y | M.SameFace x y}
def joined (M : CombinatorialMap D) : Prop :=
  ∀ ⦃x⦄, x ∈ M.darts → ∀ ⦃y⦄, y ∈ M.darts → M.Linked x y

def euler (M : CombinatorialMap D) : Prop :=
  M.vertices.ncard + M.faces.ncard = M.edges.ncard + 2

def genusRank (M : CombinatorialMap D) : ℕ := M.edges.ncard + 1 - M.vertices.ncard

@[simp] theorem vertex_eq : vertex M x = vertex M y ↔ M.SameVertex x y :=
  Set.setOf_eq_setOf_iff M.sameVertex_equivalence

@[simp] theorem region_eq : region M x = region M y ↔ M.SameFace x y :=
  Set.setOf_eq_setOf_iff M.sameFace_equivalence

@[simp] theorem edge_rev (M : CombinatorialMap D) (x : D) : edge M (M.rev x) = edge M x := by
  rw [edge, edge, M.rev_rev, Set.pair_comm]

theorem edge_eq : edge M x = edge M y ↔ x = y ∨ x = M.rev y := by
  constructor
  · intro h
    have h' : x ∈ edge M x := Or.inl rfl
    rw [h] at h'
    exact h'
  · rintro (rfl | rfl)
    · rfl
    · exact edge_rev M y

theorem own (M : CombinatorialMap D) (x : D) : x ∈ vertex M x := SameCycle.refl M.rot x

@[simp] theorem vertex_rot (M : CombinatorialMap D) (x : D) :
    vertex M (M.rot x) = vertex M x :=
  vertex_eq.mpr (sameVertex_rot _).symm

theorem class_mem (hx : x ∈ M.darts) : vertex M x ∈ M.vertices := ⟨x, hx, rfl⟩

theorem pair_mem (hx : x ∈ M.darts) : edge M x ∈ M.edges := ⟨x, hx, rfl⟩

theorem rev_active (hx : x ∈ M.darts) : M.rev x ∈ M.darts := rev_mem_darts_iff.mpr hx

theorem rot_active (hx : x ∈ M.darts) : M.rot x ∈ M.darts := M.rot_mem_darts_iff.mpr hx

theorem face_active (hx : x ∈ M.darts) : M.face x ∈ M.darts := face_mem_darts_iff.mpr hx

theorem rev_neq (hx : x ∈ M.darts) : M.rev x ≠ x := hx

theorem joined.single (hj : joined M) (hx : x ∈ M.darts) :
    M.components = {{y | M.Linked x y}} := by
  ext s
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (Set.setOf_eq_setOf_iff linked_equivalence).mpr (hj hy hx)
  · rintro (rfl : s = _)
    exact ⟨x, hx, rfl⟩

theorem joined.plane (hj : joined M) (hx : x ∈ M.darts) : M.IsPlanar ↔ euler M := by
  unfold IsPlanar eulerChar euler
  rw [hj.single hx, Set.ncard_singleton]
  omega

variable [Finite D]

theorem own_active (hx : x ∈ M.darts) (hy : y ∈ vertex M x) : y ∈ M.darts :=
  (mem_darts_of_sameVertex hy).mp hx

theorem leaf_iff (M : CombinatorialMap D) (x : D) :
    M.rot x = x ↔ vertex M x = {x} := by
  constructor
  · intro hx
    ext y
    constructor
    · intro hy
      obtain ⟨i, rfl⟩ := (show M.rot.SameCycle x y from hy).exists_nat_pow_eq
      exact (show Function.IsFixedPt M.rot x from hx).iterate i
    · intro hy
      rw [show y = x from hy]
      exact own M x
  · intro h
    have e : M.rot x ∈ vertex M x := sameVertex_rot _
    rw [h] at e
    exact e

theorem leaf_size : M.rot x = x ↔ (vertex M x).ncard = 1 := by
  rw [leaf_iff, Set.ncard_eq_one]
  exact ⟨fun h => ⟨x, h⟩, fun ⟨a, ha⟩ => by
    have hm := own M x
    rw [ha] at hm
    exact (show x = a from hm).symm ▸ ha⟩

end
end CoopMinimumFaces
