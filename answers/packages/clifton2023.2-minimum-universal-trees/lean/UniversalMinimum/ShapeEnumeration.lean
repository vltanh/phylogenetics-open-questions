module

public import UniversalMinimum.Profiles

@[expose] public section

namespace UniversalMinimum

/-- A size-ordered enumeration of rooted shapes includes one orientation of
each target. Equal-sized daughters are allowed in both orders. -/
def shapes (n : ℕ) : List Tree :=
  if h : n ≤ 1 then if n=1 then [.leaf] else [] else
    (List.range (n/2)).attach.flatMap fun k =>
      have ik := List.mem_range.mp k.property
      let a := k.val+1
      let b := n-a
      (shapes a).flatMap fun x => (shapes b).map fun y => .node x y
termination_by n
decreasing_by all_goals omega

theorem shape_size {n : ℕ} {T : Tree} (mem : T ∈ shapes n) : leaves T=n := by
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    rw [shapes] at mem
    by_cases small : n ≤ 1
    · by_cases z : n=1
      · simp [z] at mem; simp [mem,leaves,z]
      · simp [small,z] at mem
    · simp only [dite_eq_right small,List.mem_flatMap,List.mem_map] at mem
      obtain ⟨k,_,a,am,b,bm,rfl⟩ := mem
      have bound := List.mem_range.mp k.property
      rw [leaves,ih (k.val+1) (by omega) am,ih (n-(k.val+1)) (by omega) bm]
      omega

theorem shapes_cover (T : Tree) : ∃ K ∈ shapes (leaves T), Emb T K := by
  induction T with
  | leaf => exact ⟨.leaf,by rw [leaves,shapes];simp,.leaf _⟩
  | node a b ia ib =>
    obtain ⟨a',ma,ea⟩ := ia
    obtain ⟨b',mb,eb⟩ := ib
    have make {x y : Tree} (mx : x ∈ shapes (leaves a)) (my : y ∈ shapes (leaves b))
        (hb : leaves a ≤ leaves b) : .node x y ∈ shapes (leaves (.node a b)) := by
      have pa := leaves_pos a; have pb := leaves_pos b
      rw [leaves,shapes,dite_eq_right (by omega : ¬ leaves a+leaves b ≤ 1)]
      simp only [List.mem_flatMap,List.mem_map]
      let k : {k // k ∈ List.range ((leaves a+leaves b)/2)} :=
        ⟨leaves a-1,List.mem_range.mpr (by omega)⟩
      exact ⟨k,by simp,x,by convert mx using 2;dsimp [k];omega,
        y,by convert my using 2;dsimp [k];omega,rfl⟩
    by_cases small : leaves a ≤ leaves b
    · exact ⟨.node a' b',make ma mb small,.branch ea eb⟩
    · have pa := leaves_pos a; have pb := leaves_pos b
      refine ⟨.node b' a',?_,.flip eb ea⟩
      rw [leaves,shapes,dite_eq_right (by omega : ¬ leaves a+leaves b ≤ 1)]
      simp only [List.mem_flatMap,List.mem_map]
      let k : {k // k ∈ List.range ((leaves a+leaves b)/2)} :=
        ⟨leaves b-1,List.mem_range.mpr (by omega)⟩
      exact ⟨k,by simp,b',by convert mb using 2;dsimp [k];omega,
        a',by convert ma using 2;dsimp [k];omega,rfl⟩

theorem shape_universal {n : ℕ} {H : Tree} (h : ∀ K ∈ shapes n, Emb K H) : Universal n H := by
  intro T size
  obtain ⟨K,km,e⟩ := shapes_cover T
  exact e.trans (h K (size ▸ km))

end UniversalMinimum
