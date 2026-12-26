module
public import UniversalFive.Scale
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T : Profile n} {X Y : Finset (Fin n)} {a b : ℕ}

theorem Avoid.plus (u : Avoid T X a) (v : Avoid T Y b) : Avoid T (X ∪ Y) (a+b) := by
  by_cases p : X.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp p,empty_union]; exact v.mono (Subset.refl _) (by omega)
  by_cases sub : Y ⊆ X
  · rw [union_eq_left.mpr sub]
    exact u.mono (Subset.refl _) (by omega)
  obtain ⟨x,hx⟩ := p
  obtain ⟨y,_,hy⟩ := not_subset.mp sub
  obtain ⟨D,hD⟩ := u
  obtain ⟨F,hF⟩ := v
  let f (i : Fin n) := if i ∈ X then x else y
  let G (i : Fin n) := if i ∈ X then D else F
  refine ⟨Dendro.graft f D G,?_⟩
  intro A s hm
  have inside (i) (B : Finset (Fin n)) (bs : B ⊆ A)
      (hf : ∀ j ∈ B, f j = i) : Match T (G i).tree B := by
    intro j k l m hj hk hl hm' q
    exact (Dendro.inner f D G (hf _ hj) (hf _ hk) (hf _ hl) (hf _ hm')).mp
      (hm (bs hj) (bs hk) (bs hl) (bs hm') q)
  have h₁ : Match T D.tree (A ∩ X) := by
    simpa [G,hx] using inside x (A ∩ X) inter_subset_left
      (fun i e => by simp [f,(mem_inter.mp e).2])
  have h₂ : Match T F.tree (A \ X) := by
    simpa [G,hy] using inside y (A \ X) sdiff_subset
      (fun i e => by simp [f,(mem_sdiff.mp e).2])
  have le := hD _ inter_subset_right h₁
  have le' := hF _ (show A \ X ⊆ Y from
    fun i e => (mem_union.mp (s (mem_sdiff.mp e).1)).resolve_left (mem_sdiff.mp e).2) h₂
  have := card_inter_add_card_sdiff A X
  omega

theorem avoid_family (I : Finset ℕ) (F : ℕ → Finset (Fin n)) (k : ℕ → ℕ)
    (ok : ∀ i ∈ I, Avoid T (F i) (k i)) :
    Avoid T (I.biUnion F) (∑ i ∈ I, k i) := by
  induction I using Finset.induction_on with
  | empty => apply cheap; simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (ok i (mem_insert_self _ _)).plus (ih fun j e => ok j (mem_insert_of_mem e))

theorem Avoid.size {k : ℕ} (h : Avoid T univ b) (u : universal k T) : k ≤ b := by
  obtain ⟨D,d⟩ := h
  obtain ⟨f,eq⟩ := u.2 D.tree D.binary_tree
  have le : Match T D.tree (univ.image f) := by
    intro i j k l a b c e
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    obtain ⟨k,_,rfl⟩ := mem_image.mp c
    obtain ⟨l,_,rfl⟩ := mem_image.mp e
    exact (eq i j k l).mp
  simpa [card_image_of_injective _ f.injective] using d _ (subset_univ _) le

/-- A finite obstruction for any choice of scales and per-scale budgets. -/
theorem scale_bound {n k L : ℕ} (h : hasHost k n) (hn : n ≤ 2^L) (I : Finset ℕ)
    (ip : ∀ t ∈ I, 0 < t) (b : ℕ → ℕ) (cover : L < ∑ t ∈ I, (b t + 1)) :
    k ≤ 1 + ∑ t ∈ I, ((1+2*(L*2^t))*(2*L+4))^(b t + 1) := by
  by_cases small : n = 0
  · exact h.1.trans (by omega)
  obtain ⟨_,T,u⟩ := h
  let r : Fin n := ⟨0,by omega⟩
  let X := univ.erase r
  have cl : Clade T r X := by
    refine ⟨by simp [X],?_⟩
    intro _ _ c _ _ hc _ ne
    exact (hc (mem_erase.mpr ⟨ne,mem_univ c⟩)).elim
  have hx : height X ≤ L :=
    height_le.mpr ((card_le_univ X).trans (by simpa using hn))
  obtain ⟨c,hc,hc'⟩ := level u.1 hn cl I ip
  let F (t : ℕ) := X.filter fun x => c x t ≤ b t
  have join := avoid_family I F (fun t => cost L t ^ (b t+1))
    (fun t e => (hc' _ e (b t)).bound u.1 hx)
  have one : Avoid T {r} 1 := cheap (by simp)
  have subset : univ ⊆ {r} ∪ I.biUnion F := by
    intro x _
    by_cases e : x = r
    · simp [e]
    have mem : x ∈ X := mem_erase.mpr ⟨e,mem_univ x⟩
    apply mem_union.mpr
    right
    by_contra bad
    have z : ∑ t ∈ I, (b t + 1) ≤ ∑ t ∈ I, c x t := by
      refine sum_le_sum fun t ht => ?_
      by_contra! q
      exact bad (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨mem,by omega⟩⟩)
    exact (not_le.mpr cover) (z.trans ((hc x mem).trans hx))
  exact ((one.plus join).mono subset le_rfl).size u

end UniversalFive
