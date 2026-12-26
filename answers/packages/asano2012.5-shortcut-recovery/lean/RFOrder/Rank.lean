module
public import RFOrder.Defs
@[expose] public noncomputable section
namespace RFOrder
open Finset Relation
open scoped Classical

theorem nested {V L : Type} [Fintype L] (G : Net V L) (x y : V) (p : reach G x y) :
    cl G y ⊆ cl G x := by
  intro i h
  simp only [cl, mem_filter, mem_univ, true_and] at h ⊢
  exact p.trans h

theorem strictRank {V L : Type} [Fintype V] [Fintype L] (G : Net V L)
    (x y : V) (p : reach G x y) (ne : x ≠ y) (eq : cl G x = cl G y) :
    rank G y < rank G x := by
  apply card_lt_card
  constructor
  · intro z hz
    simp only [below, fiber, mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz.1.trans eq.symm, p.trans hz.2.1, fun h => ne (G.anti x y p (h.symm ▸ hz.2.1))⟩
  · intro sub
    have hy : y ∈ below G x := by simp [below, fiber, p, ne, eq]
    simpa [below] using sub hy

theorem inject {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (h : PCC G) :
    Function.Injective (code G) := by
  intro x y e
  obtain ⟨eq, same⟩ := Prod.mk.inj e
  by_contra ne
  rcases h x y eq.ge with p|p
  · have := strictRank G x y p ne eq
    omega
  · have := strictRank G y x p (Ne.symm ne) eq.symm
    omega

theorem ranks {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (h : PCC G)
    (c : Finset L) : (fiber G c).image (rank G) = range (fiber G c).card := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    rw [mem_range]
    apply card_lt_card
    have eq : cl G x = c := (mem_filter.mp hx).2
    constructor
    · unfold below
      rw [eq]
      exact filter_subset _ _
    · intro sub
      simpa [below] using sub hx
  rw [card_range]
  apply ge_of_eq
  apply card_image_iff.mpr
  intro x hx y hy same
  apply inject G h
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) same

theorem matchCode {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (counts : ∀ c, (fiber G c).card = (fiber H c).card) (x : V) :
    ∃ y, code H y = code G x := by
  have h : rank G x ∈ (fiber H (cl G x)).image (rank H) := by
    rw [ranks H q, ← counts, ← ranks G p]
    exact mem_image_of_mem _ (by simp [fiber])
  obtain ⟨y,hy,same⟩ := mem_image.mp h
  exact ⟨y, Prod.ext (mem_filter.mp hy).2 same⟩

theorem alignment {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (counts : ∀ c, (fiber G c).card = (fiber H c).card) :
    ∃ e : V ≃ W, ∀ x, code H (e x) = code G x := by
  choose f hf using matchCode G H p q counts
  have hi : Function.Injective f := by
    intro x y eq
    apply inject G p
    rw [← hf, ← hf y, eq]
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := matchCode H G q p (fun c => (counts c).symm) y
    exact ⟨x, inject H q ((hf x).trans hx)⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩, hf⟩

theorem readOrder {V L : Type} [Fintype V] [Fintype L] (G : Net V L) (p : PCC G)
    (x y : V) : reach G x y ↔
    cl G y ⊆ cl G x ∧ (cl G x = cl G y → rank G y ≤ rank G x) := by
  constructor
  · intro h
    refine ⟨nested G _ _ h, fun eq => ?_⟩
    by_cases e : x = y
    · rw [e]
    exact (strictRank G _ _ h e eq).le
  rintro ⟨sub,lt⟩
  rcases p x y sub with h|h
  · exact h
  by_cases e : y = x
  · rw [e]; exact .refl
  have eq := Subset.antisymm (nested G _ _ h) sub
  exact False.elim ((strictRank G _ _ h e eq.symm).not_ge (lt eq))

end RFOrder
