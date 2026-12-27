module
public import LevelTwoWern.Frame
public import LevelTwoWern.Normalized
public import LevelTwoWern.Degree
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset
open scoped Classical

theorem make_frame (N : Network) (v : Valid N) (s : SimpleSuppression N) (g : GirthSix N)
    (B : Finset ℕ) (hB : B = N.vertices.erase N.root \ N.leaves) (hsize : B.card = 8)
    (hedges : (Edges N B).card = 9) (hl : N.leaves.card = 6) :
    ∃ F : Frame N, univ.image F.pos = B := by
  obtain ⟨T⟩ := core_eight N B g (by omega) hsize
  obtain ⟨inj,im,adj⟩ := arm_adjacency N B T hedges.le
  have live (i : Fin 8) : T.pos i ∈ N.vertices.erase N.root ∧ T.pos i ∉ N.leaves :=
    mem_sdiff.mp ((im.trans hB).subset (mem_image_of_mem _ (mem_univ i)))
  have size : ∀ i : Fin 6, (template (port i)).card = 2 := by decide +kernel
  have one (i : Fin 6) : ∃ y ∈ N.leaves, UAdj N y (T.pos (port i)) := by
    have out := network_degree N v s _ (live (port i)).1
    rw [ite_eq_right (live (port i)).2] at out
    have inside : (neighbors N B (T.pos (port i))).card = 2 := by
      rw [← T.neighbor_eq hedges.le,card_image_of_injective _ inj,size]
    by_contra! no
    have sub : neighbors N (N.vertices.erase N.root) (T.pos (port i)) ⊆
        neighbors N B (T.pos (port i)) := by
      intro y hy
      obtain ⟨m,e⟩ := mem_neighbors.mp hy
      exact mem_neighbors.mpr ⟨hB.symm.subset (mem_sdiff.mpr ⟨m,fun tip => no y tip e.symm⟩),e⟩
    have := card_le_card sub
    omega
  choose tip belongs edge using one
  have unique : Function.Injective tip := by
    intro i j eq
    have matchPos := inj (leaf_single v (belongs i) (edge i) (eq.symm ▸ edge j))
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val matchPos))
  have all : univ.image tip = N.leaves := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => belongs i) ?_
    rw [card_image_of_injective _ unique,hl,card_univ,Fintype.card_fin]
  have tips (x : ℕ) : x ∈ N.leaves ↔ ∃ i, tip i = x := by
    rw [← all,mem_image]
    simp
  have body (x : ℕ) : x ∈ N.vertices.erase N.root ↔
      (∃ i, T.pos i = x) ∨ (∃ i, tip i = x) := by
    rw [← tips]
    constructor
    · intro hx
      by_cases leaf : x ∈ N.leaves
      · exact .inr leaf
      obtain ⟨i,_,hi⟩ := mem_image.mp ((im.trans hB).symm.subset (mem_sdiff.mpr ⟨hx,leaf⟩))
      exact .inl ⟨i,hi⟩
    · rintro (⟨i,rfl⟩|leaf)
      · exact (live i).1
      · exact v.2.1 leaf
  have pendant (i : Fin 6) (x : ℕ) : UAdj N (tip i) x ↔ x = T.pos (port i) := by
    exact ⟨fun e => leaf_single v (belongs i) e (edge i),fun eq => eq.symm ▸ edge i⟩
  exact ⟨⟨T.pos,tip,inj,unique,body,tips,fun i => (live i).2,adj,pendant⟩,im⟩

end LevelTwoWern
