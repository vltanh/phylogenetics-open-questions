module
public import JointPipSMC.Defs

public section

namespace JointPipSMC

theorem pathSize_append (p q : List Step) :
    pathSize (p ++ q) =
      ((pathSize p).1 + (pathSize q).1, (pathSize p).2.1 + (pathSize q).2.1,
        (pathSize p).2.2 + (pathSize q).2.2) := by
  induction p with
  | nil => simp [pathSize]
  | cons s p ih =>
      rcases hp : pathSize p with ⟨i,j,r⟩
      rcases hq : pathSize q with ⟨a,b,c⟩
      rw [hp,hq] at ih
      cases s <;> simp [pathSize, hp, ih, Nat.add_right_comm]

theorem path_counts (p : List Step) :
    (pathSize p).2.2 ≤ min (pathSize p).1 (pathSize p).2.1 ∧
      p.length = (pathSize p).1 + (pathSize p).2.1 - (pathSize p).2.2 := by
  induction p with
  | nil => simp [pathSize]
  | cons s p ih =>
      rcases hp : pathSize p with ⟨i,j,r⟩
      have hi : r ≤ i ∧ r ≤ j := by simpa [hp, le_min_iff] using ih.1
      have hl : p.length = i+j-r := by simpa [hp] using ih.2
      cases s <;> simp [pathSize,hp,hl,le_min_iff,hi] <;> omega

theorem pathProduct_append (w : Weights) (p q : List Step) (i j : ℕ) :
    pathProduct w (p ++ q) i j =
      pathProduct w p i j *
        pathProduct w q (i + (pathSize p).1) (j + (pathSize p).2.1) := by
  induction p generalizing i j with
  | nil => simp [pathProduct,pathSize]
  | cons s p ih =>
      rcases hp : pathSize p with ⟨a,b,c⟩
      cases s <;> simp [pathProduct,pathSize,hp,ih,mul_assoc,Nat.add_right_comm,Nat.add_assoc]

private theorem snoc_mem_map (p : List Step) (s t : Step) (l : List (List Step)) :
    p ++ [s] ∈ l.map (· ++ [t]) ↔ s = t ∧ p ∈ l := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨q,hq,he⟩
    have ht := congrArg List.getLast? he
    simp at ht
    subst t
    exact ⟨rfl, List.append_cancel_right he ▸ hq⟩
  · rintro ⟨rfl,hp⟩
    exact ⟨p,hp,rfl⟩

/-- Each enumerated path has the prescribed counts, and all paths with those counts occur. -/
theorem mem_pathsWithPairs (i j r : ℕ) (p : List Step) :
    p ∈ pathsWithPairs i j r ↔ pathSize p = (i,j,r) := by
  induction p using List.reverseRecOn generalizing i j r with
  | nil =>
      cases i <;> cases j <;> cases r <;> simp [pathsWithPairs, pathSize, List.mem_map]
  | append_singleton p s ih =>
      rcases hp : pathSize p with ⟨a,b,c⟩
      have bounds : c ≤ a ∧ c ≤ b := by simpa [hp, le_min_iff] using (path_counts p).1
      cases i <;> cases j <;> cases r <;> cases s <;>
        simp [pathsWithPairs, snoc_mem_map, ih, pathSize_append, pathSize, hp]

private theorem snoc_injective (s : Step) : Function.Injective (fun p : List Step => p ++ [s]) :=
  fun _ _ h => List.append_cancel_right h

private theorem distinct_last (s t : Step) (h : s ≠ t) (p q : List Step) :
    p ++ [s] ≠ q ++ [t] := by
  intro eq
  have hx := congrArg List.getLast? eq
  exact h (by simpa using hx)

private theorem snoc_groups_disjoint (s t : Step) (h : s ≠ t)
    (l r : List (List Step)) :
    ∀ p ∈ l.map (· ++ [s]), ∀ q ∈ r.map (· ++ [t]), p ≠ q := by
  intro p hp q hq
  obtain ⟨p', _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq
  exact distinct_last s t h p' q'

theorem pathsWithPairs_nodup (i j r : ℕ) : (pathsWithPairs i j r).Nodup := by
  fun_induction pathsWithPairs i j r with
  | case1 => simp
  | case2 => simp
  | case3 _ _ ih => exact ih.map (snoc_injective _)
  | case4 _ _ ih => exact ih.map (snoc_injective _)
  | case5 _ _ h₁ h₂ =>
      rw [List.nodup_append]
      exact ⟨h₁.map (snoc_injective _), h₂.map (snoc_injective _),
        snoc_groups_disjoint _ _ (by decide) _ _⟩
  | case6 _ _ _ h₁ h₂ h₃ =>
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨h₁.map (snoc_injective _), h₂.map (snoc_injective _),
        snoc_groups_disjoint _ _ (by decide) _ _⟩, h₃.map (snoc_injective _), ?_⟩
      intro p hp q hq
      rcases List.mem_append.mp hp with hm | hm
      · exact snoc_groups_disjoint _ _ (by decide) _ _ p hm q hq
      · exact snoc_groups_disjoint _ _ (by decide) _ _ p hm q hq

theorem mem_paths (i j : ℕ) (p : List Step) :
    p ∈ paths i j ↔ (pathSize p).1 = i ∧ (pathSize p).2.1 = j := by
  simp only [paths,List.mem_flatMap,List.mem_range,mem_pathsWithPairs]
  constructor
  · rintro ⟨r,_,hr⟩
    simp [hr]
  · rintro ⟨hi,hj⟩
    refine ⟨(pathSize p).2.2, ?_, ?_⟩
    · have hb := (path_counts p).1
      omega
    · exact Prod.ext hi (Prod.ext hj rfl)

theorem paths_nodup (i j : ℕ) : (paths i j).Nodup := by
  rw [paths,List.nodup_flatMap]
  refine ⟨fun r _ => pathsWithPairs_nodup i j r, ?_⟩
  apply List.pairwise_lt_range.imp
  intro r s hrs
  apply List.disjoint_left.mpr
  intro p hpr hps
  have h := (mem_pathsWithPairs i j r p).mp hpr
  have h' := (mem_pathsWithPairs i j s p).mp hps
  simp [h] at h'
  omega

end JointPipSMC
