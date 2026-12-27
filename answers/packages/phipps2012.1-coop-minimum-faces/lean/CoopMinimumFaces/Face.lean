module

public import CoopMinimumFaces.Coding

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm Function CombinatorialMap

variable {D : Type} [Finite D] {M : CombinatorialMap D} {x y : D} {g : PlaneMap}

theorem orbit_trace (f : Perm D) (a : D) (u : D → ℕ) (q : ℕ → ℕ)
    (h : ∀ n : ℕ, q^[n] (u a) = u ((f ^ n) a))
    (hi : ∀ y, f.SameCycle a y → u y = u a → y = a)
    (m : ℕ) (hm : minimalPeriod f a ≤ m) :
    u a :: (((List.range m).map fun k => q^[k+1] (u a)).takeWhile (fun d => d != u a)) =
      (cycleList f a).map u := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (period_pos f a).ne'
  change minimalPeriod f a = k+1 at hk
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hk ▸ hm : k + 1 ≤ m)
  have small : ∀ z ∈ (List.range k).map (fun i => q^[i+1] (u a)), (z != u a) = true := by
    intro z hz
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hz
    have ilt := List.mem_range.mp hi'
    apply bne_iff_ne.mpr
    rw [h]
    intro e
    exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero _)
      (show i+1 < minimalPeriod f a by omega)
      (hi _ ((sameCycle_pow_right (n := i+1)).mpr (SameCycle.refl f a)) e)
  have close : q^[k+1] (u a) = u a := by
    rw [h, ← hk]
    exact congrArg u (show (f ^ minimalPeriod f a) a = a from isPeriodicPt_minimalPeriod f a)
  rw [hr, List.range_add, List.range_succ, List.append_assoc, List.map_append,
    List.takeWhile_append_of_pos small, List.singleton_append, List.map_cons, close,
    List.takeWhile_cons_of_neg (by simp), List.append_nil]
  apply List.ext_getElem (by simp [cycleList, hk])
  intro i h1 h2
  cases i with
  | zero => simp [cycleList]
  | succ i => simp [cycleList, h]

theorem fold_min (l : List ℕ) (u : ℕ) : l.foldl min u ∈ u :: l ∧
    ∀ v ∈ u :: l, l.foldl min u ≤ v := by
  exact List.min?_eq_some_iff.mp (show (u :: l).min? = some (l.foldl min u) from rfl)

namespace Coding

variable (C : Coding M g)

theorem face_trace (hx : x ∈ M.darts) :
    faceOrbit g (C.code x) = (cycleList M.face x).map C.code := by
  refine orbit_trace _ _ _ _ ?_ ?_ _ ?_
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn : (M.face ^ n) x ∈ M.darts :=
        (pow_mem_darts_iff (M := M) (fun _ => face_mem_darts_iff) _ _).mpr hx
      rw [iterate_succ_apply', ih, ← C.face_step hn, pow_succ', mul_apply]
  · intro y h
    exact C.index.injOn ((mem_darts_of_sameFace h).mp hx) hx
  · have hf : ∀ y ∈ cycleList M.face x, y ∈ M.darts := fun _ h =>
      (mem_darts_of_sameFace ((mem_cycle _ _).mp h)).mp hx
    have hn : ((cycleList M.face x).map C.code).Nodup := (nodup_cycle _ _).map_on
      fun _ hy _ hz => C.index.injOn (hf _ hy) (hf _ hz)
    have hl : ((cycleList M.face x).map C.code) ⊆ List.range (2*g.edges.length) := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact List.mem_range.mpr (in_dartSet.mp (C.index_mem (hf _ hy)))
    simpa [cycleList] using hn.length_le_of_subset hl

theorem face_min (hx : x ∈ M.darts) :
    (∃ y, M.SameFace x y ∧ C.code y = faceRep g (C.code x)) ∧
    ∀ y, M.SameFace x y → faceRep g (C.code x) ≤ C.code y := by
  have h := fold_min (faceOrbit g (C.code x)) (C.code x)
  change faceRep g (C.code x) ∈ C.code x :: faceOrbit g (C.code x) ∧
    ∀ v ∈ C.code x :: faceOrbit g (C.code x), faceRep g (C.code x) ≤ v at h
  rw [C.face_trace hx] at h
  constructor
  · rcases List.mem_cons.mp h.1 with e | h'
    · exact ⟨x, SameCycle.refl _ _, e.symm⟩
    · obtain ⟨y, hy, he⟩ := List.mem_map.mp h'
      exact ⟨y, (mem_cycle _ _).mp hy, he⟩
  · intro y hy
    exact h.2 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ((mem_cycle _ _).mpr hy)))

theorem faceRep_eq (hx : x ∈ M.darts) (hy : y ∈ M.darts) :
    faceRep g (C.code x) = faceRep g (C.code y) ↔ M.SameFace x y := by
  obtain ⟨⟨r, hr, er⟩, hx'⟩ := C.face_min hx
  obtain ⟨⟨s, hs, es⟩, hy'⟩ := C.face_min hy
  constructor
  · intro he
    have hrs := C.index.injOn ((mem_darts_of_sameFace hr).mp hx) ((mem_darts_of_sameFace hs).mp hy)
      (er.trans (he.trans es.symm))
    subst s
    exact hr.trans hs.symm
  · intro he
    exact le_antisymm (es ▸ hx' _ (he.trans hs)) (er ▸ hy' _ (he.symm.trans hr))

include C in
theorem num_faces : (allFaces g).card = M.faces.ncard := by
  rw [allFaces, ← Set.ncard_coe_finset, coe_image, ← C.index.image_eq, Set.image_image]
  exact image_size (g := region M) fun _ hx _ hy => (C.faceRep_eq hx hy).trans region_eq.symm

end Coding

end
end CoopMinimumFaces
