module

public import CoopMinimumFaces.CornerOrder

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

variable [Finite D] {b : D} {i j : Fin n}

structure Slot (M : CombinatorialMap D) (w : D → ℚ) (t : Fin n → D)
    (i : Fin n) (a b : D) : Prop extends Layout M w t where
  emptyA : M.rev a = a
  emptyB : M.rev b = b
  ne : a ≠ b

namespace Slot

variable (S : Slot M w t i a b)

def add (H : Slot M w t i a b) : CombinatorialMap D :=
  M.insertEdge a b (M.rot⁻¹ (t i)) b H.emptyA H.emptyB H.ne
    (Or.inl (inv_live.mpr (H.live i))) (Or.inr rfl)

def mark (_ : Slot M w t i a b) : Fin n → D := ⇑(swap b (t i)) ∘ t
def len (_ : Slot M w t i a b) : D → ℚ := fun x => if x ∈ M.darts then w x else 0

theorem darts : S.add.darts = insert a (insert b M.darts) := darts_insertEdge
theorem old (hx : x ∈ M.darts) : x ∈ S.add.darts := by
  rw [S.darts]
  exact Or.inr (Or.inr hx)

theorem activeA : a ∈ S.add.darts := by simp [S.darts]
theorem activeB : b ∈ S.add.darts := by simp [S.darts]

theorem revA : S.add.rev a = b := by simp [add, insertEdge, S.emptyA]
theorem revB : S.add.rev b = a := by simp [add, insertEdge, S.emptyB]
theorem rev_old (hx : x ∈ M.darts) : S.add.rev x = M.rev x :=
  swap_rev_apply_of_mem_darts S.emptyA S.emptyB hx

theorem rotA : S.add.rot a = t i := by simp [add, insertEdge]
theorem rotB : S.add.rot b = b := by
  have ne := (ne_of_mem_darts (inv_live.mpr (S.live i)) S.emptyB).symm
  simpa only [add, insertEdge, swap_self, Perm.mul_apply, refl_apply, swap_apply_of_ne_of_ne ne S.ne.symm] using M.rot_eq_self b S.emptyB

theorem faceB : S.add.face b = t i := by rw [face, Perm.mul_apply, S.revB, S.rotA]

theorem kept (hx : x ∈ M.darts) : x ∈ S.add.keep {a} := by
  rw [mem_keep_singleton, S.revA]
  exact ⟨ne_of_mem_darts hx S.emptyA, ne_of_mem_darts hx S.emptyB⟩

theorem unchanged (hx : x ∈ M.darts) (hy : y ∈ M.darts) :
    S.add.SameVertex x y ↔ M.SameVertex x y := by
  rw [← sameVertex_delete_iff _ (S.kept hx) (S.kept hy)]
  rw [show S.add.delete {a} = M from delete_insertEdge]

theorem tip {x : D} (e : S.add.SameVertex b x) : x = b := e.symm.eq_of_right S.rotB

theorem joins : joined S.add := by
  have reach : ∀ x ∈ S.add.darts, S.add.Linked x (t i) := by
    intro x h
    rw [S.darts] at h
    have ha : S.add.Linked a (t i) := S.rotA ▸ linked_rot a
    rcases h with e | e | hx
    · rw [e]; exact ha
    · rw [e]
      exact linked_equivalence.trans (show S.add.Linked b a by simpa only [S.revB] using linked_rev (M := S.add) b) ha
    · apply linked_of_linked_delete (T := {a})
      rw [show S.add.delete {a} = M from delete_insertEdge]
      exact S.connect hx (S.live i)
  exact fun _ hx _ hy => linked_equivalence.trans (reach _ hx) (linked_equivalence.symm (reach _ hy))

theorem rank : genusRank S.add = genusRank M := by
  have hd : S.add.delete {a} = M := delete_insertEdge
  have he := edges_delete_one S.activeA
  have hv := vertices_delete_one S.activeA
  have start : (S.add.endDarts a a).Nonempty :=
    ⟨t i, ⟨S.old (S.live i), S.kept (S.live i)⟩, sameVertex_of_rot_eq S.rotA⟩
  have stop : ¬ (S.add.endDarts a b).Nonempty := by
    rintro ⟨z, ⟨_, hz⟩, e⟩
    exact (mem_keep_singleton.mp hz).2 ((S.tip e).trans S.revA.symm)
  have ne : ¬ S.add.SameVertex a b := fun h => S.ne (S.tip h.symm)
  rw [hd] at he
  rw [hd, S.revA] at hv
  simp only [start, stop, ne, and_false, ↓reduceIte] at hv
  unfold genusRank
  omega

theorem at_i : S.mark i = b := by simp [mark]
theorem at_j (h : j ≠ i) : S.mark j = t j := by
  exact swap_apply_of_ne_of_ne (ne_of_mem_darts (S.live j) S.emptyB) (S.inj.ne h)

include S in
theorem outsideA : a ∉ Set.range t := by
  rintro ⟨j, e⟩
  exact ne_of_mem_darts (S.live j) S.emptyA e

include S in
theorem outsideB : b ∉ Set.range t := by
  rintro ⟨j, e⟩
  exact ne_of_mem_darts (S.live j) S.emptyB e

theorem order : ordered S.add.face S.mark := by
  have old : ordered S.add.face t := by
    let y := M.rot⁻¹ (t i)
    have hb : (M.face * swap (M.rev y) a) b = b := by
      have ne := (ne_of_mem_darts (rev_active (inv_live.mpr (S.live i))) S.emptyB).symm
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne ne S.ne.symm, face, Perm.mul_apply,
        S.emptyB, M.rot_eq_self b S.emptyB]
    have ha : M.face a = a := by rw [face, Perm.mul_apply, S.emptyA, M.rot_eq_self a S.emptyA]
    intro j
    rw [add, face_insertEdge, S.emptyB, show swap b b = (1 : Perm D) from swap_self b, mul_one, drop_fixed _ _ _ _ hb S.outsideB,
      drop_fixed _ _ _ _ ha S.outsideA, S.boundary]
  exact old.move S.outsideB S.faceB

theorem leaf_other (h : j ≠ i) (e : M.rot (t j) = t j) : S.add.rot (S.mark j) = S.mark j := by
  rw [S.at_j h]
  have ne : t j ≠ M.rot⁻¹ (t i) := by
    intro he
    have := congrArg M.rot he
    exact S.inj.ne h (by simpa [e] using this)
  simp only [add, insertEdge, swap_self, Perm.mul_apply, refl_apply,
    swap_apply_of_ne_of_ne ne (ne_of_mem_darts (S.live j) S.emptyA), e]

end Slot

end
end CoopMinimumFaces
