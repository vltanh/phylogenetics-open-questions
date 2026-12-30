module

public import CassThreeTrees.Defs
public import CassThreeTrees.Exhaustion

@[expose] public section
namespace CassThreeTrees

section

open Finset

theorem allowed_iff {p : Profile} {x : Cluster} {need i j : Nat} :
    (i,j) ∈ allowed p x need ↔ i ≤ j ∧ j < p.tags.length ∧
      coversPair need (profileAt p x i) (profileAt p x j) = true := by
  unfold allowed
  constructor
  · intro h
    obtain ⟨u, hu, hv⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨v,hv,h⟩ := List.mem_filterMap.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_drop_iff_getElem.mp hv
    simp only [List.getElem_map, List.getElem_range] at h
    simp only [List.length_map,List.length_range] at hb
    split at h
    · rename_i hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by omega, by omega, hp⟩
    · contradiction
  · rintro ⟨hi,hj,hp⟩
    apply List.mem_flatMap.mpr
    refine ⟨(i,profileAt p x i), List.mem_map.mpr
      ⟨i,List.mem_range.mpr (lt_of_le_of_lt hi hj), rfl⟩,?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨(j,profileAt p x j), List.mem_drop_iff_getElem.mpr
      ⟨j-i, by simp only [List.length_map,List.length_range]; omega, ?_⟩,?_⟩
    · simp only [List.getElem_map,List.getElem_range,Nat.add_sub_of_le hi]
    · simp only [hp, ↓reduceIte]

theorem raw_mem {p : Policy} {k : Nat} {s : State} {q : Profile} {g : Diagram}
    (h : RawCass p k s q g) : q ∈ search (choices p) k s := by
  induction h with
  | tree h => simp [search,h]
  | grow d i j h hs hc ih =>
    rw [search]
    exact List.mem_flatMap.mpr ⟨d,h,List.mem_flatMap.mpr
      ⟨_,ih,List.mem_map.mpr ⟨(i,j),hc,rfl⟩⟩⟩

theorem flexible_exhaustion {k : Nat} (h : k ≤ 3) : search flexible k initial = [] := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
  · exact zero_fails
  · exact one_fails
  · exact two_fail
  · exact three_fail

theorem cass_has_no_raw_candidate_through_three (p : Policy) {k : Nat} (bound : k ≤ 3) :
    ¬∃ q g, RawCass p k initial q g := by
  rintro ⟨q,g,h⟩
  have hs := search_included p k initial (raw_mem h)
  rw [flexible_exhaustion bound] at hs
  contradiction

end

end CassThreeTrees
