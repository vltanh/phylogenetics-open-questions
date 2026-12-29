module
public import BNNICertificates.Protect
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

def compatible (s t : Side) := s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

theorem compatible.flip (h : compatible s t) : compatible t s := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  exact .inr (.inr h.symm)

theorem size_le (hn : 3 ≤ n) (h : ∀ s ∈ F, Admits n s)
    (k : ∀ s ∈ F, ∀ t ∈ F, compatible s t) : F.card ≤ n - 3 := by
  let X := («universe» n).erase 0
  have xn : X.card = n - 1 := by simp [X,«universe»,card_erase_of_mem,show 0 < n by omega]
  have e : X ∉ F := by
    intro m
    have z := (h _ m).2.2.2
    omega
  have sub (s) (hs : s ∈ F) : s ⊆ X :=
    fun i hi => mem_erase.mpr ⟨fun q => (h _ hs).2.1 (q ▸ hi),(h _ hs).1 hi⟩
  have l : Family X (insert X F) := by
    constructor
    · intro s hs
      rcases mem_insert.mp hs with rfl|m
      · exact ⟨Subset.refl _,by omega⟩
      exact ⟨sub _ m,(h _ m).2.2.1⟩
    intro s hs t ht
    rcases mem_insert.mp hs with rfl|m <;> rcases mem_insert.mp ht with rfl|u
    · exact .inl (Subset.refl _)
    · exact .inr (.inl (sub _ u))
    · exact .inl (sub _ m)
    exact k _ m _ u
  have z := (l.saturated (card_pos.mp (by omega))).1
  rw [card_insert_of_notMem e] at z
  omega

namespace Ports
variable {k : ℕ} (P : Ports n k)

include P in
theorem zero : 0 ∈ «universe» k := mem_range.mpr (by have := P.many; omega)

theorem part (hi : i ∈ «universe» k) : P.block i ⊆ «universe» n := by
  intro x hx
  rw [← P.union]
  exact mem_biUnion.mpr ⟨i,hi,hx⟩

theorem test (hs : s ⊆ «universe» k) (hi : i ∈ «universe» k) {x} (hx : x ∈ P.block i) :
    x ∈ P.expand s ↔ i ∈ s := by
  constructor
  · intro m
    obtain ⟨j,hj,u⟩ := mem_biUnion.mp m
    by_contra e
    exact disjoint_left.mp (P.separate _ hi _ (hs hj) (fun he => e (he.symm ▸ hj))) hx u
  exact fun z => mem_biUnion.mpr ⟨_,z,hx⟩

theorem mono (h : s ⊆ t) : P.expand s ⊆ P.expand t := by
  intro x hx
  obtain ⟨j,hj,u⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨j,h hj,u⟩

theorem reflect (hs : s ⊆ «universe» k) (ht : t ⊆ «universe» k)
    (h : P.expand s ⊆ P.expand t) : s ⊆ t := by
  intro i hi
  obtain ⟨x,hx⟩ := P.live i (hs hi)
  exact (P.test ht (hs hi) hx).mp (h ((P.test hs (hs hi) hx).mpr hi))

theorem inject (hs : s ⊆ «universe» k) (ht : t ⊆ «universe» k)
    (e : P.expand s = P.expand t) : s = t :=
  Subset.antisymm (P.reflect hs ht e.subset) (P.reflect ht hs e.symm.subset)

theorem expand_sub (hs : s ⊆ «universe» k) : P.expand s ⊆ «universe» n := by
  rw [← P.union]
  exact P.mono hs

theorem count (hs : s ⊆ «universe» k) : s.card ≤ (P.expand s).card := by
  have d : (↑s : Set _).PairwiseDisjoint P.block :=
    fun i hi j hj e => P.separate _ (hs hi) _ (hs hj) e
  rw [expand,card_biUnion d]
  simpa using sum_le_sum (s := s) (f := fun _ => (1:ℕ)) (g := fun i => (P.block i).card)
    (fun i hi => card_pos.mpr (P.live i (hs hi)))

theorem out (hs : s ⊆ «universe» k) :
    P.expand («universe» k \ s) = «universe» n \ P.expand s := by
  ext x
  constructor
  · intro m
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp m
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨P.part u hx,mt (P.test hs u hx).mp v⟩
  intro m
  obtain ⟨u,v⟩ := mem_sdiff.mp m
  rw [← P.union] at u
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp u
  exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,mt (P.test hs hi hx).mpr v⟩,hx⟩

theorem valid (h : Admits k s) : Admits n (P.expand s) := by
  have z := P.expand_sub h.1
  refine ⟨z,mt (P.test h.1 P.zero P.root).mp h.2.1,h.2.2.1.trans (P.count h.1),?_⟩
  have b := P.count (sdiff_subset : «universe» k \ s ⊆ «universe» k)
  rw [P.out h.1,card_sdiff_of_subset z,card_sdiff_of_subset h.1,«universe»,«universe»,
    card_range,card_range] at b
  have := h.2.2.2
  have := P.many
  omega

end Ports
end BNNICertificates
