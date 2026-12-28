module

public import CoopMinimumFaces.SplitMap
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

variable {f g c : Perm D} {A : Set D}

theorem back_power (f : Perm D) (x : D) {k i : ℕ} (hi : i ≤ k) :
    (f⁻¹ ^ i) ((f ^ k) x) = (f ^ (k-i)) x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add, Perm.mul_apply, inv_pow, Nat.add_sub_cancel_left]
  simp

theorem map_power (h : ∀ x, c (f x) = g (c x)) (k : ℕ) (x : D) :
    (g ^ k) (c x) = c ((f ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ' f, Perm.mul_apply, Perm.mul_apply, ih, h]

def mirror (M : CombinatorialMap D) : CombinatorialMap D where
  rev := M.rev
  rot := M.rot⁻¹
  rev_rev := M.rev_rev
  rot_eq_self := by
    intro x hx
    apply M.rot.injective
    simp [M.rot_eq_self _ hx]

@[simp] theorem mirror_rev : (mirror M).rev = M.rev := rfl
@[simp] theorem mirror_rot : (mirror M).rot = M.rot⁻¹ := rfl
@[simp] theorem mirror_darts : (mirror M).darts = M.darts := rfl
@[simp] theorem mirror_edges : (mirror M).edges = M.edges := rfl
@[simp] theorem mirror_same : (mirror M).SameVertex x y ↔ M.SameVertex x y := sameCycle_inv

@[simp] theorem mirror_vertex (M : CombinatorialMap D) (x : D) :
    vertex (mirror M) x = vertex M x := by ext; exact mirror_same

@[simp] theorem mirror_vertices (M : CombinatorialMap D) :
    (mirror M).vertices = M.vertices :=
  congrArg (fun f => f '' M.darts) (funext (mirror_vertex M))

@[simp] theorem inv_vertex (M : CombinatorialMap D) (x : D) :
    vertex M (M.rot⁻¹ x) = vertex M x := by
  simpa using (vertex_rot M (M.rot⁻¹ x)).symm

@[simp] theorem inv_live : M.rot⁻¹ x ∈ M.darts ↔ x ∈ M.darts := by
  simpa using (M.rot_mem_darts_iff (x := M.rot⁻¹ x)).symm

theorem mirror_face (M : CombinatorialMap D) :
    (mirror M).face = M.rot⁻¹ * M.face⁻¹ * (M.rot⁻¹)⁻¹ := by
  have e : M.rev⁻¹ = M.rev := by
    ext a
    apply M.rev.injective
    simp [M.rev_rev]
  rw [face, mirror_rot, mirror_rev, face, mul_inv_rev, e, inv_inv, mul_assoc, mul_assoc,
    inv_mul_cancel, mul_one]

theorem joined.mirror [Finite D] (h : joined M) : joined (CoopMinimumFaces.mirror M) := by
  intro x hx y hy
  have e := h hx hy
  clear hx hy
  induction e with
  | rel a b e =>
    rcases e with rfl | rfl
    · exact linked_of_sameVertex (mirror_same.mpr (sameVertex_rot _))
    · exact linked_rev _
  | refl => exact linked_equivalence.refl _
  | symm _ _ _ ih => exact linked_equivalence.symm ih
  | trans _ _ _ _ _ ih jh => exact linked_equivalence.trans ih jh

theorem mirror_faces : (mirror M).faces.ncard = M.faces.ncard := by
  have eq : M.rot ⁻¹' M.darts = (mirror M).darts := Set.ext fun _ => M.rot_mem_darts_iff
  have sub : M.darts ⊆ Set.range M.rot := fun x _ => M.rot.surjective x
  have r : ∀ x y, (mirror M).SameFace x y ↔ M.SameFace (M.rot x) (M.rot y) := by
    intro x y
    rw [SameFace, mirror_face, sameCycle_conj, inv_inv, sameCycle_inv]
    rfl
  have e := Set.ncard_image_setOf_comap M.rot.injective sub r (fun _ _ y _ => M.rot.surjective y)
  rw [eq] at e
  exact e

theorem mirror_walk : walk (mirror M) x p y ↔ walk M x p y := by
  induction p generalizing x with
  | nil => exact mirror_same
  | cons a p ih => simp only [walk, mirror_darts, mirror_same, mirror_rev, ih]

variable [Finite D]

theorem firstReturn_back (hx : x ∈ A) (e : f.firstReturn A x = y) : (f⁻¹).firstReturn A y = x := by
  rw [firstReturn_apply f hx] at e
  subst y
  obtain ⟨h0, hA, hm⟩ := f.returnTime_spec hx
  have e : (f⁻¹ ^ f.returnTime A x) ((f ^ f.returnTime A x) x) = x := by
    rw [back_power f x le_rfl, Nat.sub_self, pow_zero, one_apply]
  rw [firstReturn_eq_pow _ hA h0 (e.symm ▸ hx), e]
  intro i hi hlt
  rw [back_power f x hlt.le]
  exact hm _ (by omega) (by omega)

theorem firstReturn_map (h : ∀ x, c (f x) = g (c x)) (hx : x ∈ A) :
    g.firstReturn (c '' A) (c x) = c (f.firstReturn A x) := by
  obtain ⟨h0, hs, hm⟩ := f.returnTime_spec hx
  have ha : (g ^ f.returnTime A x) (c x) ∈ c '' A := by
    rw [map_power h]
    exact Set.mem_image_of_mem c hs
  have wait : ∀ i, 0 < i → i < f.returnTime A x → (g ^ i) (c x) ∉ c '' A := by
    intro i hi hlt
    rw [map_power h]
    rintro ⟨a, ha, e⟩
    exact hm i hi hlt (c.injective e ▸ ha)
  rw [firstReturn_eq_pow _ (Set.mem_image_of_mem c hx) h0 ha wait, map_power h, firstReturn_apply _ hx]

theorem ReverseLayout.reflect (R : ReverseLayout M w t) (hn : 0 < n) :
    Layout (mirror M) w (⇑(M.rot⁻¹) ∘ t) := by
  have live : ∀ i, (⇑(M.rot⁻¹) ∘ t) i ∈ (mirror M).darts :=
    fun i => inv_live.mpr (R.live i)
  refine ⟨⟨R.nonneg,R.rev⟩, live, ?_, ?_, R.connect.mirror, ?_⟩
  · intro i j e
    apply R.sep
    simpa only [Function.comp_apply, inv_vertex, mirror_vertex, vertex_eq] using
      (vertex_eq.mpr e)
  · intro i
    have hc : ∀ x, M.rot⁻¹ (M.face⁻¹ x) = (mirror M).face (M.rot⁻¹ x) := by
      intro x
      simp [mirror_face]
    have h := firstReturn_back (A := Set.range t) (Set.mem_range_self (next i))
      (f := M.face) (y := t i) (by rw [R.boundary, prev_next])
    rw [Set.range_comp, Function.comp_apply, Function.comp_apply,
      firstReturn_map hc (Set.mem_range_self i), h]
  · have he := (R.connect.plane (R.live ⟨0,hn⟩)).mp R.plane
    apply (R.connect.mirror.plane (live ⟨0,hn⟩)).mpr
    simpa [euler, mirror_faces] using he

omit [Finite D] in
theorem models.reflect (h : models M w t d) :
    models (mirror M) w (⇑(M.rot⁻¹) ∘ t) d := by
  intro i j
  have ei : M.SameVertex (M.rot⁻¹ (t i)) (t i) := vertex_eq.mp (inv_vertex _ _)
  have ej : M.SameVertex (M.rot⁻¹ (t j)) (t j) := vertex_eq.mp (inv_vertex _ _)
  obtain ⟨⟨p,hp,e⟩, hm⟩ := h i j
  exact ⟨⟨p, mirror_walk.mpr ((hp.start ei).stop ej.symm), e⟩,
    fun q hq => hm q (((mirror_walk.mp hq).start ei.symm).stop ej)⟩

end
end CoopMinimumFaces
