module

public import CoopMinimumFaces.Face

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {n : ℕ}

def next (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def prev (i : Fin n) : Fin n := ⟨if i.val = 0 then n-1 else i.val-1, by split <;> omega⟩

theorem next_val (i : Fin n) : (next i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  change (i.val+1)%n = _
  split
  · next h => rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

@[simp] theorem next_prev (i : Fin n) : next (prev i) = i := by
  ext
  rw [next_val]
  simp only [prev]
  split_ifs <;> omega

@[simp] theorem prev_next (i : Fin n) : prev (next i) = i := by
  ext
  change (if (next i).val = 0 then n-1 else (next i).val-1) = i.val
  by_cases h : i.val + 1 = n
  · simp [next_val, h]; omega
  · simp [next_val, h]

variable {D : Type} {M : CombinatorialMap D} {x y : D} {g : PlaneMap}
  {t : Fin n → D} {w : D → ℚ}

theorem marks_set (t : Fin n → D) : members (List.ofFn t) = Set.range t := by
  ext
  exact List.mem_ofFn

theorem marks_step [DecidableEq D] (ht : Function.Injective t) (i : Fin n) :
    (List.ofFn t).formPerm (t i) = t (next i) := by
  have hi : i.val < (List.ofFn t).length := by simp
  have h := List.formPerm_apply_getElem _ (List.nodup_ofFn.mpr ht) _ hi
  simpa [next] using h

structure Lengths (M : CombinatorialMap D) (w : D → ℚ) : Prop where
  nonneg : ∀ ⦃x⦄, x ∈ M.darts → 0 ≤ w x
  rev : ∀ ⦃x⦄, x ∈ M.darts → w (M.rev x) = w x

theorem list_coords {l : List D} (h : l.length = n) :
    ∃ t : Fin n → D, List.ofFn t = l := by
  subst n
  exact ⟨_, List.ofFn_get l⟩

variable [Finite D]

def ordered (f : Perm D) (t : Fin n → D) : Prop :=
  ∀ i, f.firstReturn (Set.range t) (t i) = t (next i)

theorem ordered.return_eq {f : Perm D} (h : ordered f t) (ht : Function.Injective t) :
    f.firstReturn (members (List.ofFn t)) = (List.ofFn t).formPerm := by
  rw [marks_set]
  ext x
  by_cases hx : x ∈ Set.range t
  · obtain ⟨i, rfl⟩ := hx
    exact (h i).trans (marks_step ht i).symm
  · exact (f.firstReturn_apply_of_notMem hx).trans
      (List.formPerm_apply_of_notMem (mt List.mem_ofFn.mp hx)).symm

theorem ordered.same {f : Perm D} (h : ordered f t) (ht : Function.Injective t) (i j : Fin n) :
    f.SameCycle (t i) (t j) :=
  sameCycle_of_return f (List.nodup_ofFn.mpr ht) (h.return_eq ht)
    (List.mem_ofFn.mpr ⟨i, rfl⟩) (List.mem_ofFn.mpr ⟨j, rfl⟩)

theorem ordered.sublist {f : Perm D} (h : ordered f t) (ht : Function.Injective t)
    (hn : 0 < n) : ∃ x ∈ Set.range t, (List.ofFn t).Sublist (cycleList f x) := by
  have nd := List.nodup_ofFn.mpr ht
  have e := h.return_eq ht
  cases hh : List.ofFn t with
  | nil => have := congrArg List.length hh; simp [hn.ne'] at this
  | cons a l =>
    rw [hh] at nd e
    exact ⟨a, List.mem_ofFn.mp (by simp [hh]), sublist_of_return _ _ nd e⟩

theorem ordered_of_sublist {f : Perm D} (ht : Function.Injective t)
    (h : (List.ofFn t).Sublist (cycleList f x)) : ordered f t := by
  intro i
  rw [← marks_set, return_of_sublist _ _ h, marks_step ht]

structure Layout (M : CombinatorialMap D) (w : D → ℚ) (t : Fin n → D) : Prop
    extends Lengths M w where
  live : ∀ i, t i ∈ M.darts
  sep : ∀ ⦃i j⦄, M.SameVertex (t i) (t j) → i = j
  boundary : ordered M.face t
  connect : joined M
  plane : M.IsPlanar

theorem Layout.inj (L : Layout M w t) : Function.Injective t :=
  fun _ _ e => L.sep (vertex_eq.mp (congrArg _ e))

def tips (M : CombinatorialMap D) (t : Fin n → D) : Prop :=
  ∀ i, M.rot (t i) = t i

theorem tips.unique (h : tips M t) {i : Fin n} (hy : M.SameVertex (t i) y) : y = t i := by
  have : y ∈ vertex M (t i) := hy
  rw [(leaf_iff M _).mp (h i)] at this
  exact this

namespace Coding

variable (C : Coding M g)

def records (t : Fin n → D) (w : D → ℚ) : Prop :=
  g.terminals = List.ofFn (C.name ∘ t) ∧ ∀ x ∈ M.darts, C.weight x = w x

omit [Finite D] in
theorem records.size {C : Coding M g} (h : C.records t w) : g.terminals.length = n := by
  simp [h.1]

omit [Finite D] in
theorem records.at_index {C : Coding M g} (h : C.records t w) (i : Fin n) :
    taxon g i.val = C.name (t i) := by
  simp [taxon, h.1, i.isLt]

theorem extract (h : diskEmbedded g) (hn : g.terminals.length = n) :
    ∃ t : Fin n → D, C.records t C.weight ∧ (∀ i, t i ∈ M.darts) ∧
      (∀ ⦃i j⦄, M.SameVertex (t i) (t j) → i = j) ∧ ordered M.face t := by
  obtain ⟨a, ha, hs⟩ := h.2.2.2.2.2.2
  obtain ⟨x, hx, rfl⟩ := C.index.surjOn ha
  rw [C.face_trace hx, List.map_map] at hs
  obtain ⟨l, hl, he⟩ := List.sublist_map_iff.mp hs
  have hn' : l.length = n := by simpa [he] using hn
  obtain ⟨t, rfl⟩ := list_coords hn'
  rw [List.map_ofFn] at he
  have ht : Function.Injective (C.name ∘ t) := List.nodup_ofFn.mp (he ▸ h.2.2.2.2.1)
  have active : ∀ i, t i ∈ M.darts := fun i =>
    (mem_darts_of_sameFace ((mem_cycle _ _).mp (hl.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)))).mp hx
  exact ⟨t, ⟨he, fun _ _ => rfl⟩, active, fun i j h => ht
    ((C.name_eq (active i) (active j)).mpr h), ordered_of_sublist (fun _ _ e => ht (congrArg C.name e)) hl⟩

theorem names_injective (L : Layout M w t) : Function.Injective (C.name ∘ t) :=
  fun i j e => L.sep ((C.name_eq (L.live i) (L.live j)).mp e)

theorem terminal_order (L : Layout M w t) (hn : 0 < n) (rec : C.records t w) :
    g.terminals.Nodup ∧ (∀ v ∈ g.terminals, v ∈ g.vertices) ∧
    ∃ a ∈ dartSet g, g.terminals.Sublist ((faceOrbit g a).map (source g)) := by
  rw [rec.1]
  refine ⟨List.nodup_ofFn.mpr (C.names_injective L), ?_, ?_⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact C.name_mem (L.live i)
  · obtain ⟨x, ⟨i, rfl⟩, hs⟩ := L.boundary.sublist L.inj hn
    refine ⟨C.code (t i), C.index_mem (L.live i), ?_⟩
    rw [C.face_trace (L.live i), List.map_map, ← List.map_ofFn]
    exact hs.map _

end Coding

end
end CoopMinimumFaces
