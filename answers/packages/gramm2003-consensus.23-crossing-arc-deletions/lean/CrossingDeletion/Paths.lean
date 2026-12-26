module
public import CrossingDeletion.Shrink
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {V L : Type} [DecidableEq V] {A B S T U W : Finset V} {x y : V} {f g : V → L} {k q : ℕ}

namespace Net
variable {G : Net V L}

variable {I : Type} [Fintype I] [DecidableEq I]

theorem majority_iff (G : Net V L) (S : Finset V) (P : I → Finset V)
    (x y : V) (k d : ℕ) (f : V → L) (b : L)
    (hf : G.fits S f) (he : (G.exceptional S f).card ≤ k)
    (many : 2*(k*d) < Fintype.card I)
    (paths : ∀ i, P i ⊆ S ∧ G.connected (P i) ∧ x ∈ P i ∧ y ∈ P i)
    (load : ∀ z ∈ G.exceptional S f, (univ.filter fun i => z ∈ P i).card ≤ d) :
    G.majority P x y (f x) b (k*d) ↔ f y = b := by
  let H := (G.exceptional S f).biUnion fun z => univ.filter (fun i => z ∈ P i)
  have size : H.card ≤ k*d := card_biUnion_le.trans
    ((show (∑ z ∈ G.exceptional S f, (univ.filter (fun i => z ∈ P i)).card) ≤
      (G.exceptional S f).card*d from by simpa using sum_le_sum load).trans
      (Nat.mul_le_mul_right d he))
  have r (i) (e : i ∉ H) : ∀ z ∈ P i, G.reg z (f z) := by
    intro z hz
    by_contra hn
    exact e (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨(paths i).1 hz,hn⟩,
      mem_filter.mpr ⟨mem_univ _,hz⟩⟩)
  constructor
  · intro m
    by_contra h
    apply Nat.not_le.mpr m
    refine (card_le_card ?_).trans size
    intro i hi
    by_contra e
    obtain ⟨g,hg,rg,ax,ay⟩ := (mem_filter.mp hi).2
    obtain ⟨s,c,hx,hy⟩ := paths i
    exact h ((c.unique (hf.sub s) hg (r i e) rg hx ax.symm _ hy).trans ay)
  rintro rfl
  have gt : k*d < (univ \ H).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  refine gt.trans_le (card_le_card ?_)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,f,hf.sub (paths i).1,r i (mem_sdiff.mp hi).2,rfl,rfl⟩

end Net
end CrossingDeletion
