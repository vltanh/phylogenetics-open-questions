module
public import SparseSplits.Separator
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

theorem substantial {n : ℕ} (hn : 6 ≤ n) (S : Finset ℕ)
    (hs : S ∈ certificate n) : interior n S := by
  rcases mem_union.mp hs with anchor | interval
  · simp only [anchors, mem_insert, mem_singleton] at anchor
    rcases anchor with rfl | rfl | rfl | rfl
    · refine ⟨⟨0,?_,1,?_,?_⟩,⟨2,?_,3,?_,?_⟩⟩ <;> (try simp) <;> omega
    · refine ⟨⟨1,?_,2,?_,?_⟩,⟨0,?_,3,?_,?_⟩⟩ <;> (try simp) <;> omega
    · refine ⟨⟨0,?_,n-1,?_,?_⟩,⟨1,?_,2,?_,?_⟩⟩ <;> (try simp) <;> omega
    · refine ⟨⟨n-1,?_,n-2,?_,?_⟩,⟨0,?_,1,?_,?_⟩⟩ <;> (try simp) <;> omega
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp interval
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    refine ⟨⟨1,?_,2,?_,?_⟩,⟨0,?_,n-1,?_,?_⟩⟩ <;> (try simp) <;> omega

end SparseSplits
