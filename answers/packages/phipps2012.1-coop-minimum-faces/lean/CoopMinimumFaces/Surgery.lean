module

public import CoopMinimumFaces.Encode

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

theorem genusRank_faces (h : euler M) : genusRank M = M.faces.ncard - 1 := by
  unfold euler at h
  unfold genusRank
  omega

theorem keep_iff : y ∈ M.keep {x} ↔ edge M y ≠ edge M x := by
  simp only [mem_keep_singleton, Ne, edge_eq, not_or]

theorem joined.dual (h : joined M) : joined M.dual :=
  fun _ hx _ hy => linked_dual.mpr (h hx hy)

theorem perm_ext_except {f g : Perm D} (a : D) (h : ∀ x, x ≠ a → f x = g x) :
    f = g := by
  ext x
  by_cases hx : x = a
  · subst x
    obtain ⟨y, hy⟩ := f.surjective (g a)
    have : y = a := by
      by_contra hn
      exact hn (g.injective ((h y hn).symm.trans hy))
    rwa [this] at hy
  · exact h _ hx

variable [Finite D]

omit [Finite D] in
theorem shrinks (he : euler M) (hn : euler N) (hf : N.faces.ncard ≤ M.faces.ncard) :
    genusRank N ≤ genusRank M := by
  rw [genusRank_faces he, genusRank_faces hn]
  omega

theorem joined.delete (hj : joined M) (hp : M.IsPlanar) (hx : x ∈ M.darts)
    (hf : ¬ M.SameFace x (M.rev x)) :
    joined (M.delete {x}) ∧ (M.delete {x}).faces.ncard < M.faces.ncard ∧
    (M.delete {x}).vertices.ncard ≤ M.vertices.ncard := by
  have hF := faces_delete_one_of_not_sameFace hx hf
  have hE := edges_delete_one hx
  have hV := vertices_delete_one hx
  have hf' : (M.delete {x}).faces.ncard < M.faces.ncard := by split_ifs at hF <;> omega
  have hv : (M.delete {x}).vertices.ncard ≤ M.vertices.ncard := by
    split_ifs at hV <;> first | omega | tauto
  have e := (hj.plane hx).mp hp
  have q := isPlanar_delete hp {x}
  unfold IsPlanar eulerChar at q
  unfold euler at e
  have h1 : (M.delete {x}).components.ncard ≤ 1 := by omega
  refine ⟨?_, hf', hv⟩
  intro a ha b hb
  exact (Set.setOf_eq_setOf_iff linked_equivalence).mp
    ((Set.ncard_le_one (M.delete {x}).components.toFinite).mp h1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩)

theorem joined.contract (hj : joined M) (hp : M.IsPlanar) (hx : x ∈ M.darts)
    (hv : ¬ M.SameVertex x (M.rev x)) :
    joined (M.contract {x}) ∧ (M.contract {x}).faces.ncard ≤ M.faces.ncard ∧
    (M.contract {x}).edges.ncard + 1 = M.edges.ncard := by
  have h := hj.dual.delete (isPlanar_dual_iff.mpr hp) hx (fun h => hv (sameFace_dual.mp h))
  rw [contract_eq_dual_delete_dual, faces_dual, edges_dual]
  exact ⟨h.1.dual, h.2.2, edges_delete_one (M := M.dual) hx⟩

theorem outside_swap {f : Perm D} {s : Set D}
    (hs : ∀ z ∈ s, ¬ f.SameCycle x z) :
    (f * swap x y).firstReturn s = f.firstReturn s := by
  let A := {z | ¬ f.SameCycle x z}
  have sub : s ⊆ A := fun z hz => hs z hz
  have eq : (f * swap x y).firstReturn A = f.firstReturn A := by
    apply perm_ext_except y
    intro u hu
    by_cases h : u ∈ A
    · have hu' : u ≠ x := by rintro rfl; exact h (SameCycle.refl _ _)
      have step : (f * swap x y) u = f u := by rw [mul_apply, swap_apply_of_ne_of_ne hu' hu]
      have hf : f u ∈ A := fun he => h (sameCycle_apply_right.mp he)
      rw [firstReturn_apply_of_mem _ h (step.symm ▸ hf), step, firstReturn_apply_of_mem _ h hf]
    · rw [firstReturn_apply_of_notMem _ h, firstReturn_apply_of_notMem _ h]
  rw [← Set.inter_eq_self_of_subset_right sub, ← firstReturn_firstReturn, eq, firstReturn_firstReturn]

theorem ordered.merge {f : Perm D} (h : ordered f t) (hi : Function.Injective t)
    (hf : ¬ f.SameCycle x y) :
    (f * swap x y).firstReturn (Set.range t) = f.firstReturn (Set.range t) := by
  by_cases hx : ∃ i, f.SameCycle x (t i)
  · obtain ⟨i, hi'⟩ := hx
    rw [swap_comm]
    refine outside_swap ?_
    rintro _ ⟨j, rfl⟩ e
    exact hf ((hi'.trans (h.same hi i j)).trans e.symm)
  · refine outside_swap ?_
    rintro _ ⟨i, rfl⟩ e
    exact hx ⟨_, e⟩

theorem delete_mem : y ∈ (M.delete {x}).darts ↔ y ∈ M.darts ∧ y ∈ M.keep {x} := by
  rw [darts_delete]
  rfl

theorem contract_mem : y ∈ (M.contract {x}).darts ↔ y ∈ M.darts ∧ y ∈ M.keep {x} := by
  rw [darts_contract]
  rfl

theorem delete_rev (hy : y ∈ M.keep {x}) : (M.delete {x}).rev y = M.rev y := by
  change (M.rev.firstReturn (M.keep {x})) y = _
  rw [M.firstReturn_rev_apply, ite_eq_left hy]

theorem contract_rev (hy : y ∈ M.keep {x}) : (M.contract {x}).rev y = M.rev y :=
  delete_rev hy

theorem ordered.delete (L : Layout M w t) (hf : ¬ M.SameFace x (M.rev x))
    (hk : Set.range t ⊆ M.keep {x}) : ordered (M.delete {x}).face t := by
  intro i
  rw [face_delete_singleton, firstReturn_firstReturn, Set.inter_eq_self_of_subset_right hk,
    L.boundary.merge L.inj hf, L.boundary i]

theorem ordered.contract (L : Layout M w t) (hk : Set.range t ⊆ M.keep {x}) :
    ordered (M.contract {x}).face t := by
  intro i
  rw [face_contract, firstReturn_firstReturn, Set.inter_eq_self_of_subset_right hk, L.boundary i]

end
end CoopMinimumFaces
