module
public import SidedSplits.Endpoints
public import SidedSplits.Ballots
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

theorem prefix_iff (f : X → ℝ) (A : Finset X) (hA : ProperSide univ A)
    (r : ℝ) (hr : 0 < r) :
    separated f A r ↔ ∃ z ∈ A, A = univ.filter (fun i => f i ≤ f z) ∧
      ∀ c ∉ A, f z + r ≤ f c := by
  constructor
  · intro h
    obtain ⟨z,hz,top⟩ := exists_max_image A f hA.2.1
    refine ⟨z,hz,?_,fun c hc => by linarith [h z hz c hc]⟩
    ext b
    simp only [mem_filter,mem_univ,true_and]
    refine ⟨top b,fun v => ?_⟩
    by_contra p
    linarith [h z hz b p]
  · rintro ⟨z,_,eq,h⟩ b hb c hc
    rw [eq] at hb
    linarith [(mem_filter.mp hb).2,h c hc]

theorem gap_test (f : X → ℝ) (A : Finset X) (hA : ProperSide univ A) (r : ℝ) :
    r ≤ minGap f A ↔ separated f A r := by
  have fin1 : Set.Finite {s | ∃ c ∉ A, s = f c} := by
    apply (Set.finite_range f).subset
    rintro _ ⟨c,_,rfl⟩
    exact ⟨c,rfl⟩
  have fin2 : Set.Finite {s | ∃ b ∈ A, s = f b} := by
    apply (Set.finite_range f).subset
    rintro _ ⟨b,_,rfl⟩
    exact ⟨b,rfl⟩
  constructor
  · intro h b hb c hc
    exact h.trans (sub_le_sub (csInf_le fin1.bddBelow ⟨c,hc,rfl⟩)
      (le_csSup fin2.bddAbove ⟨b,hb,rfl⟩))
  · intro h
    obtain ⟨b,hb⟩ := hA.2.1
    obtain ⟨c,hc⟩ := hA.2.2
    obtain ⟨u,hu,e⟩ := fin1.isClosed.csInf_mem
      ⟨_,c,(mem_sdiff.mp hc).2,rfl⟩ fin1.bddBelow
    obtain ⟨v,hv,d⟩ := fin2.isClosed.csSup_mem ⟨_,b,hb,rfl⟩ fin2.bddAbove
    rw [minGap,e,d]
    exact h v hv u hu

theorem gap_score (D : Dissimilarity X) (t : ℝ) (A : Finset X)
    (hA : ProperSide univ A) (r : ℝ) :
    r ≤ score univ D t A ↔
      ∀ a ∈ A, ∀ d ∉ A, r ≤ minGap (radius D t a d) A := by
  constructor
  · intro h a ha d hd
    rw [gap_test _ _ hA]
    intro b hb c hc
    rw [radial]
    exact h.trans (score_le ha hb (mem_sdiff.mpr ⟨mem_univ _,hc⟩)
      (mem_sdiff.mpr ⟨mem_univ _,hd⟩))
  · intro h
    apply le_score hA
    intro a ha b hb c hc d hd
    rw [← radial]
    exact (gap_test _ _ hA _).mp (h a ha d (mem_sdiff.mp hd).2) b hb c (mem_sdiff.mp hc).2

theorem unanimous (D : Dissimilarity X) (t : ℝ) (A : Finset X)
    (hA : ProperSide univ A) (r : ℝ) :
    r ≤ score univ D t A ↔
    (votes D t A r).card = A.card * (Fintype.card X - A.card) := by
  have count : (A ×ˢ (univ \ A)).card = A.card * (Fintype.card X - A.card) := by
    rw [card_product,card_sdiff_of_subset (subset_univ _),card_univ]
  have sub : votes D t A r ⊆ A ×ˢ (univ \ A) := filter_subset _ _
  rw [← count,gap_score D t A hA]
  constructor
  · intro h
    apply congrArg Finset.card
    apply Subset.antisymm sub
    rintro ⟨x,y⟩ p
    obtain ⟨hx,hy⟩ := mem_product.mp p
    exact mem_filter.mpr ⟨p,(gap_test _ _ hA _).mp (h x hx y (mem_sdiff.mp hy).2)⟩
  · intro e x hx y hy
    have eq := eq_of_subset_of_card_le sub e.ge
    have p : (x,y) ∈ votes D t A r := by
      rw [eq]
      exact mem_product.mpr ⟨hx,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩
    exact (gap_test _ _ hA _).mpr (mem_filter.mp p).2

end SidedSplits
