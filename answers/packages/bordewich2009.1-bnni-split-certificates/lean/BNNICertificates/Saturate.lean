module
public import BNNICertificates.View
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

namespace Ports
variable {k : ℕ} (P : Ports n k)

theorem fringe_sub : P.fringeAll F ⊆ F := by
  intro s hs
  obtain ⟨i,_,ht⟩ := mem_biUnion.mp hs
  exact (mem_filter.mp ht).1

theorem split_frame (h : P.Refines F) : P.inner F ∪ P.fringeAll F = F := by
  ext t
  constructor
  · intro m
    rcases mem_union.mp m with m|m
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp m
      exact (P.mem_view.mp hs).2
    exact P.fringe_sub m
  exact fun e => mem_union.mpr (h _ e)

theorem size (h : binary n F) (a : P.Refines F) :
    binary k (P.view F) ∧
    (P.fringeAll F).card = ∑ i ∈ «universe» k, (P.fringe F i).card ∧
    (P.fringeAll F).card = n - k ∧
    ∀ i ∈ «universe» k, (P.dirs F i).card + 1 = (P.block i).card := by
  have va (s) (hs : s ∈ P.view F) := (P.mem_view.mp hs).1
  have co (s) (hs : s ∈ P.view F) (t) (ht : t ∈ P.view F) := P.view_compat h hs ht
  have upper := size_le P.many va co
  have inner : (P.inner F).card ≤ (P.view F).card := card_image_le
  have out : (P.fringeAll F).card ≤ ∑ i ∈ «universe» k, (P.fringe F i).card := card_biUnion_le
  have d : (↑(«universe» k) : Set _).PairwiseDisjoint P.block := P.separate
  have blocks : ∑ i ∈ «universe» k, (P.block i).card = n := by
    rw [← card_biUnion d,P.union,«universe»,card_range]
  have each (i) (hi : i ∈ «universe» k) :
      (P.fringe F i).card + 1 ≤ (P.block i).card := by
    obtain ⟨valid,eq,_⟩ := P.fringe_data h hi
    rw [← eq]
    exact (valid.saturated (P.live _ hi)).1
  have cap := sum_le_sum each
  rw [blocks,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,
    show («universe» k).card = k from card_range _] at cap
  have cover := card_union_le (P.inner F) (P.fringeAll F)
  rw [P.split_frame a,h.2.1] at cover
  have hn := h.1
  have hk := P.many
  refine ⟨⟨hk,by omega,va,co⟩,by omega,by omega,?_⟩
  intro i hi
  rw [(P.fringe_data h hi).2.1]
  refine (sum_eq_sum_iff_of_le each).mp ?_ i hi
  rw [blocks,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,
    show («universe» k).card = k from card_range _]
  omega

theorem measure (h : binary n F) (a : P.Refines F) (hi : i ∈ «universe» k) :
    ∑ x ∈ P.block i, mass (P.dirs F i) x = 1 :=
  (((P.fringe_data h hi).1.saturated (P.live i hi)).2 ((P.size h a).2.2.2 i hi).symm).1

theorem outer_test (hs : Admits k s) (hi : i ∈ «universe» k) :
    ¬ P.Fr i (P.expand s) := by
  intro u
  have sub : P.side i (P.expand s) ⊆ P.block i := u
  unfold side at sub
  split at sub
  · have z := P.reflect hs.1 (singleton_subset_iff.mpr hi) (by simpa [expand] using sub)
    have le := card_le_card z
    rw [card_singleton] at le
    have := hs.2.2.1
    omega
  rw [← P.out hs.1] at sub
  have z := P.reflect (sdiff_subset : «universe» k \ s ⊆ «universe» k)
    (singleton_subset_iff.mpr hi) (by simpa [expand] using sub)
  have le := card_le_card z
  rw [card_sdiff_of_subset hs.1,«universe»,card_range,card_singleton] at le
  have := P.many
  have := hs.2.2.2
  omega

theorem separated (valid : binary n F) (hs : Admits k s) (ht : t ∈ P.fringeAll F) :
    P.expand s ≠ t ∧ compatible (P.expand s) t := by
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp ht
  have sub := (mem_filter.mp m).2
  refine ⟨fun e => P.outer_test hs hi (e.symm ▸ sub),?_⟩
  rcases P.fr_iff.mp sub with u|u
  · by_cases is : i ∈ s
    · exact .inr (.inl (fun x hx => (P.test hs.1 hi (u hx)).mpr is))
    exact .inr (.inr (disjoint_right.mpr (fun x hx hy => is ((P.test hs.1 hi (u hx)).mp hy))))
  by_cases is : i ∈ s
  · have no := (valid.2.2.1 t (mem_filter.mp m).1).2.1
    have z := u (mem_sdiff.mpr ⟨valid.anchor,no⟩)
    have ne : i ≠ 0 := fun e => hs.2.1 (e ▸ is)
    exact False.elim (disjoint_left.mp (P.separate _ hi _ P.zero ne) z P.root)
  left
  intro x hx
  by_contra bad
  exact is ((P.test hs.1 hi (u (mem_sdiff.mpr ⟨P.expand_sub hs.1 hx,bad⟩))).mp hx)

end Ports
end BNNICertificates
