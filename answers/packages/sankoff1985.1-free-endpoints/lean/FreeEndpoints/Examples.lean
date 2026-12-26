module
public import FreeEndpoints.Fast
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FreeEndpoints
open Finset
open scoped Classical

theorem external_example :
    removal 7 [⟨1,7⟩,⟨2,6⟩] ⟨1,7⟩ ⟨2,6⟩ [⟨1,5⟩] ⟨1,5⟩ := by
  refine ⟨?_,by decide,by decide,by decide,?_,by decide,by decide,?_,by unfold misses; decide,by unfold misses; decide,?_,?_⟩
  · norm_num [validFold,validArc,List.pairwise_cons]
  · norm_num [validFold,validArc,List.pairwise_cons]
  · norm_num [marked,inside,List.exists_mem_cons]
  · intro t
    fin_cases t <;> decide
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    by_cases hi : i = 1 ∨ i = 7
    · exact ⟨1,rankAt ⟨2,6⟩ i,by rcases hi with rfl|rfl <;> decide⟩
    · exact ⟨0, rankAt ⟨1,7⟩ i,by simp [columnOf,hi]⟩

theorem multiloop_example :
    removal 14 [⟨1,14⟩,⟨2,8⟩,⟨3,7⟩,⟨9,13⟩] ⟨2,8⟩ ⟨3,7⟩
      [⟨1,12⟩,⟨2,6⟩,⟨7,11⟩] ⟨2,6⟩ ∧
    children [⟨1,12⟩,⟨2,6⟩,⟨7,11⟩] ⟨1,12⟩ = [⟨2,6⟩,⟨7,11⟩] := by
  have h : children [⟨1,12⟩,⟨2,6⟩,⟨7,11⟩] ⟨1,12⟩ = [⟨2,6⟩,⟨7,11⟩] := by
    norm_num [children,directChild,inside,List.exists_mem_cons]
  refine ⟨⟨?_,by decide,by decide,by decide,?_,by decide,by decide,?_,by unfold misses; decide,by unfold misses; decide,?_,?_⟩,h⟩
  · norm_num [validFold,validArc,List.pairwise_cons]
  · norm_num [validFold,validArc,List.pairwise_cons]
  · norm_num [marked,directChild,inside,List.exists_mem_cons,h]
  · intro t
    fin_cases t <;> decide
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    by_cases hi : i = 2 ∨ i = 8
    · exact ⟨1,rankAt ⟨3,7⟩ i,by rcases hi with rfl|rfl <;> decide⟩
    · exact ⟨0, rankAt ⟨2,8⟩ i,by simp [columnOf,hi]⟩

theorem resource_exponents (r n : ℕ) (rows : 2 ≤ r) (pos : 1 ≤ n) :
    n ^ 6 ≤ n ^ (3*r) ∧ n ^ 4 ≤ n ^ (2*r) ∧
    n ^ (2*r) * n ^ 2 ≤ n ^ (3*r) ∧ n ^ (2*r) * n ^ r = n ^ (3*r) := by
  rw [← pow_add,← pow_add]
  refine ⟨Nat.pow_le_pow_right pos (by omega),Nat.pow_le_pow_right pos (by omega),
    Nat.pow_le_pow_right pos (by omega),?_⟩
  congr 1
  omega

end FreeEndpoints
