module

public import CoopMinimumFaces.Atlas

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type} {M : CombinatorialMap D} {x y : D} {g : PlaneMap}

structure Coding (M : CombinatorialMap D) (g : PlaneMap) where
  code : D → ℕ
  index : Set.BijOn code M.darts ↑(dartSet g)
  valid : validRotation g
  covered : ∀ v ∈ g.vertices, ∃ x ∈ M.darts, source g (code x) = v
  opposite : ∀ x ∈ M.darts, code (M.rev x) = twin (code x)
  turn : ∀ x ∈ M.darts,
    code (M.rot x) = (g.rotation (source g (code x))).formPerm (code x)

namespace Coding

variable (C : Coding M g)

def name (x : D) : ℕ := source g (C.code x)

def weight (x : D) : ℚ := (edgeAt g (C.code x)).weight

theorem index_mem (hx : x ∈ M.darts) : C.code x ∈ dartSet g := C.index.mapsTo hx

theorem name_mem (hx : x ∈ M.darts) : C.name x ∈ g.vertices :=
  source_mem C.valid (C.index_mem hx)

theorem row (hx : x ∈ M.darts) : C.code x ∈ g.rotation (C.name x) :=
  ((C.valid.2 _ (C.name_mem hx)).2 _).mpr ⟨C.index_mem hx, rfl⟩

theorem name_rot (hx : x ∈ M.darts) : C.name (M.rot x) = C.name x := by
  refine (((C.valid.2 _ (C.name_mem hx)).2 (C.code (M.rot x))).mp ?_).2
  rw [C.turn _ hx]
  exact List.formPerm_apply_mem_of_mem (C.row hx)

theorem weight_rev (hx : x ∈ M.darts) : C.weight (M.rev x) = C.weight x := by
  simp [weight, C.opposite x hx]

theorem face_step (hx : x ∈ M.darts) : C.code (M.face x) = faceNext g (C.code x) := by
  change C.code (M.rot (M.rev x)) = _
  rw [C.turn _ (rev_active hx), C.opposite x hx]
  have h := twin_dart.mpr (C.index_mem hx)
  let l := g.rotation (source g (twin (C.code x)))
  obtain ⟨hn, hh⟩ := C.valid.2 _ (source_mem C.valid h)
  have hl : twin (C.code x) ∈ l := (hh _).mpr ⟨h, rfl⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hl
  change l.formPerm (twin (C.code x)) =
    l[(l.idxOf (twin (C.code x)) + 1) % l.length]?.getD (twin (C.code x))
  rw [← he, List.formPerm_apply_getElem _ hn, hn.idxOf_getElem i hi,
    List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]
  rfl

theorem image_vertices : C.name '' M.darts = ↑g.vertices := by
  ext v
  exact ⟨fun ⟨_, hx, eq⟩ => eq ▸ C.name_mem hx, fun h => C.covered _ h⟩

theorem edgeIndex_eq (hx : x ∈ M.darts) (hy : y ∈ M.darts) :
    C.code x / 2 = C.code y / 2 ↔ edge M x = edge M y := by
  rw [edge_eq, ← C.index.injOn.eq_iff hx hy, ← C.index.injOn.eq_iff hx (rev_active hy),
    C.opposite y hy]
  unfold twin
  split <;> omega

include C in
theorem num_edges : g.edges.length = M.edges.ncard := by
  have h : (fun x => C.code x / 2) '' M.darts = ↑(range g.edges.length) := by
    ext i
    rw [mem_coe, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := in_dartSet.mp (C.index_mem hx)
      change C.code x / 2 < _
      omega
    · intro hi
      obtain ⟨x, hx, h⟩ := C.index.surjOn (show 2*i ∈ dartSet g from in_dartSet.mpr (by omega))
      exact ⟨x, hx, by change C.code x / 2 = i; omega⟩
  have e : ((fun x => C.code x / 2) '' M.darts).ncard = M.edges.ncard :=
    image_size (g := edge M) fun _ hx _ hy => C.edgeIndex_eq hx hy
  rw [h, Set.ncard_coe_finset, card_range] at e
  exact e

variable [Finite D]

theorem name_eq (hx : x ∈ M.darts) (hy : y ∈ M.darts) :
    C.name x = C.name y ↔ M.SameVertex x y := by
  have step : ∀ k : ℕ, C.name ((M.rot ^ k) x) = C.name x ∧
      C.code ((M.rot ^ k) x) = ((g.rotation (C.name x)).formPerm ^ k) (C.code x) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hz : (M.rot ^ k) x ∈ M.darts :=
        (pow_mem_darts_iff (M := M) (fun _ => M.rot_mem_darts_iff) _ _).mpr hx
      rw [pow_succ', mul_apply, C.turn _ hz, C.name_rot hz]
      exact ⟨ih.1, by rw [show source g _ = C.name x from ih.1, ih.2, pow_succ', mul_apply]⟩
  constructor
  · intro h
    have hy' : C.code y ∈ g.rotation (C.name x) := h.symm ▸ C.row hy
    let l := g.rotation (C.name x)
    have hc : l.formPerm.IsCycleOn ↑l.toFinset := by
      simpa [List.coe_toFinset] using (C.valid.2 _ (C.name_mem hx)).1.isCycleOn_formPerm
    obtain ⟨k, _, hk⟩ := hc.exists_pow_eq (List.mem_toFinset.mpr (C.row hx))
      (List.mem_toFinset.mpr hy')
    have hxy := C.index.injOn
      ((pow_mem_darts_iff (M := M) (fun _ => M.rot_mem_darts_iff) k x).mpr hx)
      hy ((step k).2.trans hk)
    rw [← hxy]
    exact sameCycle_pow_right.mpr (SameCycle.refl _ _)
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    exact (step k).1.symm

include C in
theorem num_vertices : g.vertices.card = M.vertices.ncard := by
  have e : (C.name '' M.darts).ncard = M.vertices.ncard :=
    image_size (g := vertex M) fun _ hx _ hy => (C.name_eq hx hy).trans vertex_eq.symm
  simpa [C.image_vertices] using e

theorem degree (hx : x ∈ M.darts) : (g.rotation (C.name x)).length = (vertex M x).ncard := by
  have hv := C.valid.2 _ (C.name_mem hx)
  have h : C.code '' vertex M x = ↑(g.rotation (C.name x)).toFinset := by
    ext a
    rw [mem_coe, List.mem_toFinset, hv.2]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨C.index_mem (own_active hx hy), ((C.name_eq hx (own_active hx hy)).mpr hy).symm⟩
    · rintro ⟨ha, e⟩
      obtain ⟨y, hy, rfl⟩ := C.index.surjOn ha
      exact ⟨_, (C.name_eq hx hy).mp e.symm, rfl⟩
  rw [← List.toFinset_card_of_nodup hv.1, ← Set.ncard_coe_finset, ← h]
  exact (Set.ncard_image_iff (vertex M x).toFinite).mpr (C.index.injOn.mono fun _ hy => own_active hx hy)

end Coding

end
end CoopMinimumFaces
