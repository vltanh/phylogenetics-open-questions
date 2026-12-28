module

public import BoundaryTrees.Support

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}
variable {D : Law} {Q : Signal X}

variable {o : X}

lemma tip_laminar (x : X) (m : o ∉ s) :
    tip o x ⊆ s ∨ s ⊆ tip o x ∨ Disjoint (tip o x) s := by
  unfold tip
  split
  · right;left
    exact fun y h => mem_erase.mpr ⟨fun e => m (e ▸ h),mem_univ _⟩
  by_cases k : x ∈ s
  · exact Or.inl (singleton_subset_iff.mpr k)
  exact Or.inr (Or.inr (disjoint_singleton_left.mpr k))

lemma tip_no (o x : X) : o ∉ tip o x := by
  unfold tip
  split
  · simp
  next h => simp [Ne.symm h]

lemma canopy_no (m : ∀ s ∈ supported Q, o ∉ s) (b : s ∈ canopy o Q) : o ∉ s := by
  rcases mem_union.mp b with k|k
  · exact m _ k
  obtain ⟨x,_,rfl⟩ := mem_image.mp k
  exact tip_no o x

lemma canopy_laminar (m : ∀ s ∈ supported Q, o ∉ s) (l : laminar (supported Q)) :
    laminar (canopy o Q) := by
  intro s hs t ht
  rcases mem_union.mp hs with a|a
  · rcases mem_union.mp ht with b|b
    · exact l _ a _ b
    obtain ⟨x,_,rfl⟩ := mem_image.mp b
    rcases tip_laminar x (m _ a) with y|y|y
    · exact Or.inr (Or.inl y)
    · exact Or.inl y
    exact Or.inr (Or.inr y.symm)
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  exact tip_laminar x (canopy_no m ht)

lemma tip_nonempty (z : 2 ≤ Fintype.card X) (o x : X) : (tip o x).Nonempty := by
  unfold tip
  split
  · rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ]
    omega
  exact singleton_nonempty _

def witnessTree (z : 2 ≤ Fintype.card X) (m : ∀ s ∈ supported Q, o ∉ s)
    (l : laminar (supported Q)) : TreeSplits X o where
  sides := canopy o Q
  nonempty s h := by
    rcases mem_union.mp h with b|b
    · exact (in_supported.mp b).1
    obtain ⟨x,_,rfl⟩ := mem_image.mp b
    exact tip_nonempty z _ x
  noAnchor _ b := canopy_no m b
  compatible := canopy_laminar m l
  terminalSplit x := mem_union_right _ (mem_image_of_mem (tip o) (mem_univ x))

/-- `thm:canopy` Topology-free tree recognition by support and compatibility. -/
theorem Proof.any_tree {X : Type} [Fintype X] [DecidableEq X] (z : 2 ≤ Fintype.card X)
    (D : Law) (h : D.strict = false) (o : X) (Q : Signal X) (q : healthy Q) :
    (∃ t : TreeSplits X o, Q ∈ D.slice t.sides one) ↔
    (∀ r, r ≠ 0 → outside univ r → index Q r = 0) ∧ laminar (supported Q) ∧
    ∀ s ∈ supported Q, o ∉ s ∧ D.accepts (splitSpectrum Q s) := by
  constructor
  · rintro ⟨t,k⟩
    obtain ⟨f,b,u⟩ := (criterion h q).mp k
    exact ⟨f,fun _ j _ a => t.compatible _ (b j) _ (b a),fun _ j => ⟨t.noAnchor _ (b j),u _ j⟩⟩
  rintro ⟨f,l,m⟩
  exact ⟨witnessTree z (fun _ a => (m _ a).1) l,(criterion h q).mpr
    ⟨f,subset_union_left,fun _ a => (m _ a).2⟩⟩

end
end BoundaryTrees
