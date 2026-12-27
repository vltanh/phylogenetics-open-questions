module

public import CoopMinimumFaces.Splice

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

def backOrdered (f : Perm D) (t : Fin n → D) :=
  ∀ i, f.firstReturn (Set.range t) (t i) = t (prev i)

structure ReverseLayout (M : CombinatorialMap D) (w : D → ℚ) (t : Fin n → D) : Prop
    extends Lengths M w where
  live : ∀ i, t i ∈ M.darts
  sep : ∀ ⦃i j⦄, M.SameVertex (t i) (t j) → i = j
  boundary : backOrdered M.face t
  connect : joined M
  plane : M.IsPlanar

theorem ReverseLayout.shift (R : ReverseLayout M w t) :
    ReverseLayout M w (t ∘ prev) := by
  have e : Set.range (t ∘ prev) = Set.range t := by
    ext x
    exact ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩, fun ⟨i,hi⟩ => ⟨next i, by simp [hi]⟩⟩
  refine ⟨R.toLengths, fun _ => R.live _, ?_, ?_, R.connect, R.plane⟩
  · intro i j h
    have h' : prev i = prev j := R.sep h
    simpa using congrArg next h'
  · intro i
    rw [e]
    exact R.boundary _

def splice (M : CombinatorialMap D) (t : Fin n → D) : Perm D :=
  (M.face.firstReturn (Set.range t))⁻¹

theorem splice_off (hx : x ∉ Set.range t) : splice M t x = x := by
  apply (M.face.firstReturn (Set.range t)).injective
  simp [splice, M.face.firstReturn_apply_of_notMem hx]

namespace Layout

variable (L : Layout M w t)

include L in
theorem splice_on (i : Fin n) : splice M t (t i) = t (prev i) := by
  apply (M.face.firstReturn (Set.range t)).injective
  simp [splice, L.boundary (prev i)]

def splitMap (L : Layout M w t) : CombinatorialMap D where
  rot := splice M t * M.face
  rev := M.rev
  rev_rev := M.rev_rev
  rot_eq_self := by
    intro x hx
    have h : x ∉ Set.range t := by
      rintro ⟨i, rfl⟩
      exact L.live i hx
    rw [Perm.mul_apply, face, Perm.mul_apply, hx, M.rot_eq_self x hx, splice_off h]

@[simp] theorem split_rev : L.splitMap.rev = M.rev := rfl
@[simp] theorem split_darts : L.splitMap.darts = M.darts := rfl
@[simp] theorem split_edges : L.splitMap.edges = M.edges := rfl
theorem split_rot : L.splitMap.rot = splice M t * M.face := rfl
theorem split_face : L.splitMap.face = splice M t * M.rot := by
  rw [face, split_rot, split_rev, mul_assoc, face_mul_rev]

theorem return_split_rot : L.splitMap.rot.firstReturn (Set.range t) = 1 := by
  rw [split_rot, firstReturn_left _ _ (fun _ h => splice_off h), splice, inv_mul_cancel]

theorem return_split_face : L.splitMap.face.firstReturn (Set.range t) = splice M t := by
  rw [split_face, firstReturn_left _ _ (fun _ h => splice_off h), fixed_return L, mul_one]

theorem sep_split ⦃i j⦄ (h : L.splitMap.SameVertex (t i) (t j)) : i = j := by
  have e := (sameCycle_firstReturn_iff L.splitMap.rot (Set.mem_range_self i)
    (Set.mem_range_self j)).mpr h
  rw [L.return_split_rot, sameCycle_one] at e
  exact L.inj e

theorem merged (i j : Fin n) : L.splitMap.SameFace (t i) (t j) := by
  have e := L.boundary.same L.inj i j
  rw [SameFace, ← sameCycle_firstReturn_iff _ (Set.mem_range_self i) (Set.mem_range_self j),
    L.return_split_face, splice, sameCycle_inv, sameCycle_firstReturn_iff _ (Set.mem_range_self i)
    (Set.mem_range_self j)]
  exact e

theorem split_joined : joined L.splitMap := by
  have step : ∀ x, L.splitMap.Linked (splice M t x) x := by
    intro x
    by_cases h : x ∈ Set.range t
    · obtain ⟨i, rfl⟩ := h
      rw [L.splice_on]
      exact linked_dual.mp (linked_of_sameVertex (L.merged _ _))
    · rw [splice_off h]
      exact linked_equivalence.refl _
  intro x hx y hy
  have e := linked_iff.mp ((linked_dual.mpr (L.connect hx hy)))
  clear hy
  induction e with
  | refl => exact linked_equivalence.refl _
  | @tail a b _ e ih =>
    refine linked_equivalence.trans ih ?_
    rcases e with rfl | rfl
    · exact linked_equivalence.trans (linked_rot a) (step (M.face a))
    · exact linked_rev _

theorem split_sizes (hn : 0 < n) :
    L.splitMap.vertices.ncard + 1 = M.faces.ncard + n ∧
    L.splitMap.faces.ncard + n = M.vertices.ncard + 1 := by
  have sub : Set.range t ⊆ M.darts := by rintro _ ⟨i, rfl⟩; exact L.live i
  constructor
  · have h := splice_count M.face (splice M t) (fun _ h => splice_off h) sub
    rw [joined_size hn (L.boundary.same L.inj), ← split_rot L, split_size L.sep_split] at h
    exact h
  · have h := splice_count M.rot (splice M t) (fun _ h => splice_off h) sub
    rw [split_size L.sep, ← split_face L, joined_size hn L.merged] at h
    exact h

theorem reverse_layout (hn : 0 < n) : ReverseLayout L.splitMap w t := by
  refine ⟨⟨L.nonneg,L.rev⟩, L.live, L.sep_split, ?_, L.split_joined, ?_⟩
  · intro i
    rw [L.return_split_face, L.splice_on]
  · have h := (L.connect.plane (L.live ⟨0,hn⟩)).mp L.plane
    have h' := L.split_sizes hn
    apply (L.split_joined.plane (L.live ⟨0,hn⟩)).mpr
    unfold euler at h ⊢
    rw [L.split_edges]
    omega

end Layout

end
end CoopMinimumFaces
