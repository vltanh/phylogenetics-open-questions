module

public import CoopMinimumFaces.Edges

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

structure Plain (M : CombinatorialMap D) : Prop where
  noLoop : ∀ ⦃x⦄, x ∈ M.darts → ¬ M.SameVertex x (M.rev x)
  unique : ∀ ⦃x⦄, x ∈ M.darts → ∀ ⦃y⦄, y ∈ M.darts →
    M.SameVertex x y → M.SameVertex (M.rev x) (M.rev y) → x = y

theorem Ordering.plain (E : Ordering M) (v : D → ℕ)
    (idv : ∀ x y, v x = v y ↔ M.SameVertex x y)
    (e : g.edges = E.row.map (item M v w)) (h : Plain M) : simple g := by
  unfold simple
  rw [e, List.map_map]
  constructor
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact fun he => h.noLoop (E.live hx) ((idv _ _).mp he)
  · refine E.nodup.map_on ?_
    intro x hx y hy eq
    simp only [Function.comp_apply, item, Prod.mk.injEq] at eq
    have : (v x = v y ∧ v (M.rev x) = v (M.rev y)) ∨
        (v x = v (M.rev y) ∧ v (M.rev x) = v y) := by omega
    rcases this with ⟨he, hf⟩ | ⟨he, hf⟩
    · exact h.unique (E.live hx) (E.live hy) ((idv _ _).mp he) ((idv _ _).mp hf)
    · have e' := h.unique (E.live hx) (rev_active (E.live hy)) ((idv _ _).mp he)
        ((idv _ _).mp (by rw [M.rev_rev, hf]))
      exact ((E.choose (E.live hy)).mp hy (e' ▸ hx)).elim

variable [Finite D]

theorem Ordering.rotations (E : Ordering M) (v : D → ℕ)
    (idv : ∀ x y, v x = v y ↔ M.SameVertex x y) (a : ℕ) :
    ∃ r : List ℕ, r.Nodup ∧
      (∀ d, d ∈ r ↔ ∃ x ∈ M.darts, E.code x = d ∧ v x = a) ∧
      ∀ x ∈ M.darts, v x = a → E.code (M.rot x) = r.formPerm (E.code x) := by
  by_cases h : ∃ x ∈ M.darts, v x = a
  · obtain ⟨x, hx, rfl⟩ := h
    let l := cycleList M.rot x
    have active : ∀ y ∈ l, y ∈ M.darts := fun y hy =>
      own_active hx ((mem_cycle _ _).mp hy)
    have nd : (l.map E.code).Nodup := (nodup_cycle _ _).map_on
      (fun _ hy _ hz => E.inj (active _ hy) (active _ hz))
    refine ⟨l.map E.code, nd, ?_, ?_⟩
    · intro d
      rw [List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, active y hy, rfl, ((idv _ _).mpr ((mem_cycle _ _).mp hy)).symm⟩
      · rintro ⟨y, _, rfl, e⟩
        exact ⟨y, (mem_cycle _ _).mpr ((idv _ _).mp e.symm), rfl⟩
    · intro y _ e
      have hy := (mem_cycle M.rot x).mpr ((idv _ _).mp e.symm)
      rw [map_formPerm _ nd hy, form_cycle _ _ hy]
  · refine ⟨[], List.nodup_nil, fun d => ?_, fun x hx e => (h ⟨x, hx, e⟩).elim⟩
    exact ⟨fun he => (List.not_mem_nil he).elim, fun ⟨x, hx, _, e⟩ => (h ⟨x, hx, e⟩).elim⟩

theorem encode (L : Layout M w t) :
    ∃ g, (Plain M → simple g) ∧ ∃ C : Coding M g, C.records t w := by
  obtain ⟨E⟩ := order_exists M
  obtain ⟨f, hf⟩ := enumerate_nat (Set D)
  let v := f ∘ vertex M
  have idv : ∀ x y, v x = v y ↔ M.SameVertex x y := fun x y =>
    hf.eq_iff.trans vertex_eq
  choose r nr mr tr using E.rotations v idv
  let g : PlaneMap := ⟨(tab M.darts).image v, E.row.map (Ordering.item M v w), r, List.ofFn (v ∘ t)⟩
  have e : g.edges = E.row.map (Ordering.item M v w) := rfl
  have index := E.bij e
  have read := fun x hx => E.read e L.toLengths (x := x) hx
  have vv : ∀ x ∈ M.darts, v x ∈ g.vertices :=
    fun _ hx => mem_image.mpr ⟨_, mem_tab.mpr hx, rfl⟩
  have vr : validRotation g := by
    constructor
    · intro a ha
      rw [e] at ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact ⟨vv _ (E.live hx), vv _ (rev_active (E.live hx))⟩
    · intro a _
      refine ⟨nr a, fun d => (mr a d).trans ?_⟩
      constructor
      · rintro ⟨x, hx, rfl, rfl⟩
        exact ⟨index.mapsTo hx, (read _ hx).1⟩
      · rintro ⟨hd, he⟩
        obtain ⟨x, hx, rfl⟩ := index.surjOn hd
        exact ⟨x, hx, rfl, (read _ hx).1.symm.trans he⟩
  have surj : ∀ a ∈ g.vertices, ∃ x ∈ M.darts, source g (E.code x) = a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact ⟨x, mem_tab.mp hx, (read _ (mem_tab.mp hx)).1⟩
  let C : Coding M g := ⟨E.code, index, vr, surj, fun _ => E.rev, fun x hx => by
    rw [(read _ hx).1]
    exact tr _ x hx rfl⟩
  refine ⟨g, E.plain v idv e, C, ?_, fun x hx => (read x hx).2⟩
  change List.ofFn (v ∘ t) = _
  congr 1
  funext i
  exact (read _ (L.live i)).1.symm

end
end CoopMinimumFaces
