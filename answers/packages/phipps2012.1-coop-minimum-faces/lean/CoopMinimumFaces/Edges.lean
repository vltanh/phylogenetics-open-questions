module

public import CoopMinimumFaces.Decode

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type} {M : CombinatorialMap D} {x y : D} {g : PlaneMap}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D}

theorem enumerate_nat (D : Type) [Finite D] : ∃ f : D → ℕ, Function.Injective f := by
  let := Fintype.ofFinite D
  exact ⟨Fin.val ∘ Fintype.equivFin D, Fin.val_injective.comp (Fintype.equivFin D).injective⟩

structure Ordering (M : CombinatorialMap D) where
  row : List D
  nodup : row.Nodup
  live : ∀ ⦃x⦄, x ∈ row → x ∈ M.darts
  choose : ∀ ⦃x⦄, x ∈ M.darts → (x ∈ row ↔ M.rev x ∉ row)

theorem order_exists (M : CombinatorialMap D) [Finite D] : Nonempty (Ordering M) := by
  obtain ⟨f, hi⟩ := enumerate_nat D
  let s := (tab M.darts).filter (fun x => f x < f (M.rev x))
  have eq : ∀ x, x ∈ s.toList ↔ x ∈ M.darts ∧ f x < f (M.rev x) :=
    fun x => by simp [s]
  refine ⟨⟨s.toList, s.nodup_toList, fun _ h => ((eq _).mp h).1, ?_⟩⟩
  intro x hx
  have ne := hi.ne (rev_neq hx)
  simp [eq, rev_active hx, hx, M.rev_rev]
  omega

namespace Ordering

variable (E : Ordering M)

def code (x : D) : ℕ :=
  if x ∈ E.row then 2 * E.row.idxOf x else 2 * E.row.idxOf (M.rev x) + 1

theorem odd (hx : x ∈ E.row) : E.code (M.rev x) = 2 * E.row.idxOf x + 1 := by
  simp [code, (E.choose (E.live hx)).mp hx, M.rev_rev]

theorem even (hx : x ∈ E.row) : E.code x = 2 * E.row.idxOf x := by simp [code, hx]

theorem either (hx : x ∈ M.darts) : x ∈ E.row ∨ M.rev x ∈ E.row :=
  or_iff_not_imp_left.mpr fun h => by_contra fun h' => h ((E.choose hx).mpr h')

theorem rev (hx : x ∈ M.darts) : E.code (M.rev x) = twin (E.code x) := by
  rcases E.either hx with h | h
  · rw [E.odd h, E.even h, twin_left]
  · have e := E.odd h
    rw [M.rev_rev] at e
    rw [E.even h, e, twin_right]

theorem below (hx : x ∈ M.darts) : E.code x < 2 * E.row.length := by
  rcases E.either hx with h | h
  · rw [E.even h]
    have := List.idxOf_lt_length_iff.mpr h
    omega
  · have e := E.odd h
    rw [M.rev_rev] at e
    rw [e]
    have := List.idxOf_lt_length_iff.mpr h
    omega

theorem inj : Set.InjOn E.code M.darts := by
  intro x hx y hy h
  obtain h1 | h1 := E.either hx
  · rw [E.even h1] at h
    obtain h2 | h2 := E.either hy
    · rw [E.even h2] at h
      exact (List.idxOf_inj h1).mp (by omega)
    · have e := E.odd h2
      rw [M.rev_rev] at e
      omega
  · have e := E.odd h1
    rw [M.rev_rev] at e
    obtain h2 | h2 := E.either hy
    · rw [E.even h2] at h
      omega
    · have e' := E.odd h2
      rw [M.rev_rev] at e'
      exact M.rev.injective ((List.idxOf_inj h1).mp (by omega))

theorem surj {a : ℕ} (ha : a < 2 * E.row.length) : ∃ x ∈ M.darts, E.code x = a := by
  obtain ⟨i, rfl | rfl⟩ := dart_parity a
  · have hi : i < E.row.length := by omega
    have h := List.getElem_mem (l := E.row) hi
    exact ⟨_, E.live h, by rw [E.even h, E.nodup.idxOf_getElem]⟩
  · have hi : i < E.row.length := by omega
    have h := List.getElem_mem (l := E.row) hi
    exact ⟨_, rev_active (E.live h), by rw [E.odd h, E.nodup.idxOf_getElem]⟩

def item (M : CombinatorialMap D) (v : D → ℕ) (w : D → ℚ) (x : D) : WeightedEdge :=
  ⟨v x, v (M.rev x), w x⟩

variable {v : D → ℕ}

theorem length (e : g.edges = E.row.map (item M v w)) : g.edges.length = E.row.length := by
  simp [e]

theorem bij (e : g.edges = E.row.map (item M v w)) :
    Set.BijOn E.code M.darts ↑(dartSet g) := by
  refine ⟨?_, E.inj, ?_⟩
  · intro a ha
    rw [mem_coe, in_dartSet, E.length e]
    exact E.below ha
  · intro a ha
    rw [mem_coe, in_dartSet, E.length e] at ha
    exact E.surj ha

theorem get (e : g.edges = E.row.map (item M v w)) (hx : x ∈ E.row) :
    edgeAt g (E.code x) = item M v w x := by
  have h := List.idxOf_lt_length_iff.mpr hx
  rw [edgeAt, E.even hx, Nat.mul_div_cancel_left _ (by decide : 0 < 2), e,
    List.getElem?_eq_getElem (by simpa), List.getElem_map, List.getElem_idxOf h]
  rfl

theorem read (e : g.edges = E.row.map (item M v w)) (hw : Lengths M w)
    (hx : x ∈ M.darts) : source g (E.code x) = v x ∧ (edgeAt g (E.code x)).weight = w x := by
  unfold source
  rcases E.either hx with h | h
  · rw [E.get e h, E.even h, ite_eq_left (by omega)]
    exact ⟨rfl, rfl⟩
  · have he : edgeAt g (E.code x) = item M v w (M.rev x) := by
      rw [← E.get e h, E.rev hx, edgeAt_twin]
    have h' := E.odd h
    rw [M.rev_rev] at h'
    rw [he, h', ite_eq_right (by omega)]
    simp [item, hw.rev hx, M.rev_rev]

end Ordering

end
end CoopMinimumFaces
