module

public import CoopMinimumFaces.Potential

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

variable [Finite D]

theorem joined.spread (h : joined M) {p : D → Prop} (hrot : ∀ a ∈ M.darts, p a → p (M.rot a))
    (hrev : ∀ a ∈ M.darts, p a → p (M.rev a)) (hx : x ∈ M.darts) (hp : p x)
    (hy : y ∈ M.darts) : p y := by
  have h' := linked_iff.mp (h hx hy)
  induction h' with
  | refl => exact hp
  | @tail a b ha step ih =>
    have h₁ := (mem_darts_of_linked (linked_iff.mpr ha)).mp hx
    rcases step with rfl | rfl
    · exact hrot _ h₁ (ih h₁)
    · exact hrev _ h₁ (ih h₁)

theorem hidden_exit (L : Layout M w t) (hn : 3 ≤ n) (ha : a ∈ M.darts)
    (s : (vertex M a).ncard ≤ 2) (h : ∀ i, ¬ M.SameVertex a (t i)) :
    ∃ x ∈ vertex M a, M.rot (M.rev x) ≠ M.rev x := by
  by_contra! hall
  let P := fun x => x ∈ vertex M a ∨ M.rev x ∈ vertex M a
  have rot : ∀ x ∈ M.darts, P x → P (M.rot x) := by
    rintro x _ (h | h)
    · exact Or.inl (sameCycle_apply_right.mpr h)
    · have e := hall _ h
      rw [M.rev_rev] at e
      rw [e]
      exact Or.inr h
  have rev : ∀ x ∈ M.darts, P x → P (M.rev x) := by
    intro x _ hx
    unfold P at *
    rw [M.rev_rev]
    exact hx.symm
  have sub : Set.range (M.rev ∘ t) ⊆ vertex M a := by
    rintro _ ⟨i, rfl⟩
    exact (L.connect.spread rot rev ha (Or.inl (own M a)) (L.live i)).resolve_left (h i)
  have hs := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective (M.rev.injective.comp L.inj), Nat.card_fin] at hs
  omega

structure Corner (M : CombinatorialMap D) (t : Fin n → D) (x : D) : Prop where
  live : x ∈ M.darts
  apart : ¬ M.SameVertex x (M.rev x)
  hidden : ∀ i, ¬ M.SameVertex x (t i)
  turn : M.rot (M.rev x) ≠ M.rev x
  sparse : (vertex M x).ncard ≤ 2

namespace Corner

variable (H : Corner M t x)
include H

theorem free (tips : tips M t) (i : Fin n) : ¬ M.SameVertex (M.rev x) (t i) := by
  intro h
  have he : M.rot (M.rev x) = M.rev x := by rw [tips.unique h.symm, tips i]
  exact H.turn he

theorem mark (tips : tips M t) (i : Fin n) : t i ∈ M.keep {x} := by
  rw [mem_keep_singleton]
  exact ⟨fun e => H.hidden i (e.symm ▸ SameCycle.refl _ _), fun e =>
    H.free tips i (e.symm ▸ SameCycle.refl _ _)⟩

theorem only (hy : y ∈ M.keep {x}) (hz : z ∈ M.keep {x}) (ey : M.SameVertex x y)
    (ez : M.SameVertex x z) : y = z := by
  have sub : ({x,y,z} : Set D) ⊆ vertex M x := by
    intro u hu
    rcases hu with (rfl | rfl | rfl)
    · exact own _ _
    · exact ey
    · exact ez
  have hs := (Set.ncard_le_ncard sub).trans H.sparse
  by_contra ne
  have hxy := (mem_keep_singleton.mp hy).1.symm
  have hxz := (mem_keep_singleton.mp hz).1.symm
  rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair ne] at hs
  omega

omit [Finite D] in
theorem other : M.rot (M.rev x) ∈ M.keep {x} := by
  rw [mem_keep_singleton]
  refine ⟨?_, H.turn⟩
  intro h
  have he : M.SameVertex (M.rev x) x := sameVertex_of_rot_eq h
  exact H.apart he.symm

theorem active (hy : M.SameVertex x y) : y ∈ M.darts := own_active H.live hy

theorem clear (tips : tips M t) (i : Fin n) :
    ¬ (M.SameVertex (t i) x ∨ M.SameVertex (t i) (M.rev x)) :=
  not_or.mpr ⟨fun h => H.hidden i h.symm, fun h => H.free tips i h.symm⟩

end Corner

end
end CoopMinimumFaces
