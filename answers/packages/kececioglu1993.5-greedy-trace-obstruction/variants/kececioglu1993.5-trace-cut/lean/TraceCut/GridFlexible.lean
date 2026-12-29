module

public import TraceCut.GridWitness

@[expose] public section
namespace TraceCut

noncomputable section

open Finset

theorem guard_barrier {n : ℕ} {T : Ranks n} (h : GridFlexible T)
    (i j : Fin n) (t : ℕ) (a : t ≤ T (.a i)) (b : t ≤ T (.b j)) :
    ∀ u, Guard u → t ≤ T u := by
  classical
  let P := fun q => ∃ v, Guard v ∧ T v = q
  have yes : ∃ q, P q := ⟨_,.c,by simp [Guard,turnCell,startCell],rfl⟩
  let s := Nat.find yes
  obtain ⟨x,g,e⟩ := Nat.find_spec yes
  have early (z) (l : Guard z) : s ≤ T z := Nat.find_min' yes ⟨z,l,rfl⟩
  have rev (z) (l : Guard z) : s ≤ T (turnCell z) := by
    apply early
    exact ⟨l.2, by rw [(grid_reverse z z).1]; exact l.1⟩
  intro u guard
  by_contra! k
  have le : s ≤ t := le_trans (early u guard) k.le
  obtain ⟨ext,m|m⟩ := h s
  · exact g.1 ((grid_sources ext early i (le_trans le a) x).mp (m x e)).1
  have p := grid_sources (T := fun z => T (turnCell z)) ext rev j (le_trans le b) (turnCell x)
  exact g.2 (p.mp (m x e)).1

theorem adaptive_separation {n : ℕ} {T : Ranks n} (h : GridFlexible T)
    (i j : Fin n) : T (.a i) ≠ T (.b j) := by
  intro eq
  let s := T (.a i)
  have early := guard_barrier h i j s le_rfl eq.le
  obtain ⟨ext,m|m⟩ := h s
  · exact ((grid_sources ext early i le_rfl (.b j)).mp (m _ eq.symm)).1
  have rev (z) (l : Guard z) : s ≤ T (turnCell z) := by
    apply early
    exact ⟨l.2, by rw [(grid_reverse z z).1]; exact l.1⟩
  have p := grid_sources (T := fun z => T (turnCell z)) ext rev j eq.le (.b i)
  exact (p.mp (m (.a i) rfl)).1

theorem adaptive_cost (n p w : ℕ) :
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridFlexible T ∧ gridScore p w T = r}
      (4*n*w) := by
  constructor
  · refine ⟨gridSchedule n,?_,(schedule_scores n p w).2⟩
    intro t
    refine ⟨false,.inl ?_⟩
    rintro u rfl
    exact (grid_attain n false).1.2 u
  rintro _ ⟨T,f,rfl⟩
  apply price_no_cross
  intro i j
  simp [gridCross,adaptive_separation f i j]

theorem unity_gap (K : ℕ) :
    let n := 4*K+1
    ∀ T : Ranks n, GridFlexible T → K * gridScore 1 1 T < gridOpt n 1 1 := by
  intro n T h
  have q := (adaptive_cost n 1 1).2 ⟨T,h,rfl⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left K q)
  apply lt_of_lt_of_le _ (le_max_right _ _)
  unfold n
  ring_nf
  omega

theorem fixed_size_gap (K : ℕ) (T : Ranks 1) (h : GridFlexible T) :
    K * gridScore (4*K+1) 1 T < gridOpt 1 (4*K+1) 1 := by
  have q := (adaptive_cost 1 (4*K+1) 1).2 ⟨T,h,rfl⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left K q)
  apply lt_of_lt_of_le _ (le_max_right _ _)
  omega

end

end TraceCut
