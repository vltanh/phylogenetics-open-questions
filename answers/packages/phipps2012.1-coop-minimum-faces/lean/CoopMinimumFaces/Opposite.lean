module

public import CoopMinimumFaces.ExtractPath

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

variable {r : Fin n → D} {σ : Perm D}

/-- A common dart set with opposite boundary conventions for terminal distances and gap cuts. -/
structure Opposed (M N : CombinatorialMap D) (t r : Fin n → D) (σ : Perm D) : Prop where
  rev : N.rev = M.rev
  rotate : N.rot = σ * M.face
  fixed : ∀ x, x ∉ Set.range t → σ x = x
  gap : ∀ i, (t i = r i ∧ σ (t i) = r (prev i)) ∨
    (t i = r (prev i) ∧ σ (t i) = r i)
  live : ∀ i, t i ∈ M.darts
  gaps : ∀ i, r i ∈ N.darts
  sep : ∀ ⦃i j⦄, M.SameVertex (t i) (t j) → i = j
  gap_sep : ∀ ⦃i j⦄, N.SameVertex (r i) (r j) → i = j
  joinedM : joined M
  joinedN : joined N
  size : M.edges.ncard + n + 1 = M.vertices.ncard + N.vertices.ncard

theorem Opposed.darts (P : Opposed M N t r σ) : N.darts = M.darts := by
  unfold CombinatorialMap.darts
  rw [P.rev]

theorem Opposed.edge (P : Opposed M N t r σ) (x : D) : edge N x = edge M x := by
  unfold CoopMinimumFaces.edge
  rw [P.rev]

theorem Opposed.caps (P : Opposed M N t r σ) :
    genusRank M = N.vertices.ncard - n := by
  have := P.size
  unfold genusRank
  omega

variable [Finite D]

theorem Layout.opposite (L : Layout M w t) (hn : 0 < n) :
    Opposed M L.splitMap t t (splice M t) := by
  refine ⟨L.split_rev, L.split_rot, fun _ hx => splice_off hx,
    fun i => Or.inl ⟨rfl,L.splice_on i⟩, L.live, L.live, L.sep, L.sep_split, L.connect,
    L.split_joined, ?_⟩
  have hs := L.split_sizes hn
  have he := (L.connect.plane (L.live ⟨0,hn⟩)).mp L.plane
  unfold euler at he
  omega

theorem Layout.inverse_opposite (L : Layout M w t) (hn : 0 < n) :
    Opposed L.splitMap M (t ∘ prev) t (M.face.firstReturn (Set.range t)) := by
  have R := (L.reverse_layout hn).shift
  refine ⟨L.split_rev.symm, ?_, ?_, ?_, R.live, L.live, R.sep, L.sep, R.connect,
    L.connect, ?_⟩
  · rw [L.split_face, splice, ← mul_assoc, mul_inv_cancel, one_mul]
  · intro x hx
    apply firstReturn_apply_of_notMem
    rintro ⟨i,rfl⟩
    exact hx ⟨next i, by simp⟩
  · intro i
    exact Or.inr ⟨rfl, by rw [Function.comp_apply, L.boundary, next_prev]⟩
  · rw [L.split_edges, add_comm L.splitMap.vertices.ncard]
    exact (L.opposite hn).size

def gradient (N : CombinatorialMap D) (c : Mask D) (e : Set D) : Bit :=
  ∑ x ∈ tab e, c (vertex N x)

theorem gradient_edge (N : CombinatorialMap D) (c : Mask D) (hx : x ∈ M.darts) :
    gradient N c (edge M x) = c (vertex N x) + c (vertex N (M.rev x)) := by
  have h : tab (edge M x) = {x, M.rev x} := by ext; simp [edge]
  rw [gradient, h, sum_insert (by simp [Ne.symm (rev_neq hx)]), sum_singleton]

theorem rotate_sum (M : CombinatorialMap D) (x : D) (f : D → Bit) :
    (∑ y ∈ tab (vertex M x), f (M.rot y)) = ∑ y ∈ tab (vertex M x), f y := by
  apply sum_nbij' M.rot (⇑(M.rot⁻¹)) _ _ (by simp) (by simp) (by simp)
  · intro y hy
    exact mem_tab.mpr (show M.rot.SameCycle x (M.rot y) from sameCycle_apply_right.mpr
      (mem_tab.mp hy))
  · intro y hy
    have h : vertex M x = vertex M y := vertex_eq.mpr (mem_tab.mp hy)
    exact mem_tab.mpr (show M.SameVertex x (M.rot⁻¹ y) from
      vertex_eq.mp (h.trans (inv_vertex M y).symm))

namespace Opposed

variable (P : Opposed M N t r σ)
include P

theorem telescoping (c : Mask D) (hx : x ∈ M.darts) :
    flux M (gradient N c) (vertex M x) =
      ∑ y ∈ tab (vertex M x), (c (vertex N y) + c (vertex N (σ y))) := by
  have h : ∀ y, vertex N (M.rev y) = vertex N (σ (M.rot y)) := by
    intro y
    have e := vertex_rot N (M.rev y)
    rw [P.rotate, Perm.mul_apply, face, Perm.mul_apply, M.rev_rev] at e
    exact e.symm
  unfold flux
  calc
    _ = ∑ y ∈ tab (vertex M x), (c (vertex N y) + c (vertex N (σ (M.rot y)))) := by
      refine sum_congr rfl fun y hy => ?_
      rw [gradient_edge N c (own_active hx (mem_tab.mp hy)), h]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, rotate_sum _ _ (fun y => c (vertex N (σ y)))]

theorem hidden_flux (c : Mask D) {V : Set D} (hv : V ∈ M.vertices)
    (h : ∀ i, vertex M (t i) ≠ V) : flux M (gradient N c) V = 0 := by
  obtain ⟨x, hx, e⟩ := hv
  change vertex M x = V at e
  subst V
  rw [P.telescoping c hx]
  apply sum_eq_zero
  intro y hy
  have hy' : y ∉ Set.range t := by
    rintro ⟨i, rfl⟩
    exact h i (vertex_eq.mpr (SameCycle.symm (mem_tab.mp hy)))
  rw [P.fixed _ hy', bit_double]

theorem terminal_flux (c : Mask D) (i : Fin n) :
    flux M (gradient N c) (vertex M (t i)) = c (vertex N (r i)) + c (vertex N (r (prev i))) := by
  rw [P.telescoping c (P.live i), sum_eq_single (t i)]
  · rcases P.gap i with ⟨e,h⟩ | ⟨e,h⟩
    · rw [h,e]
    · rw [h,e,add_comm]
  · intro a ha ne
    have h : a ∉ Set.range t := by
      rintro ⟨j,rfl⟩
      exact ne (congrArg t (P.sep (mem_tab.mp ha)).symm)
    rw [P.fixed _ h, bit_double]
  · exact fun h => (h (mem_tab.mpr (own M _))).elim

end Opposed

end
end CoopMinimumFaces
