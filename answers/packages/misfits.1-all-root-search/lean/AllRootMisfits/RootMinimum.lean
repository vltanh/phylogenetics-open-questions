module

public import AllRootMisfits.Scan

@[expose] public section
namespace AllRootMisfits
variable {α : Type*} [DecidableEq α]

theorem miss_le_one (s : Finset α) (a : α) : miss s a ≤ 1 := by
  unfold miss
  split_ifs <;> omega

theorem fitch_constant {X : Type*} (zero : α) (t : Tree X) :
    fitch (t.map (fun _ => zero)) = single zero := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr =>
      simp [Tree.map, fitch, hl, hr, single, join, mergeSet, mergeExtra]

/-- The slack-source row is represented by constant zero characters at every destination. -/
theorem constant_zero_cost {X : Type*} (zero : α) (t : Tree X) :
    stemCost zero (t.map (fun _ => zero)) = 0 := by
  simp [stemCost, fitch_constant, response, single, miss]

theorem mergeSet_single_mem (a : α) (s : Finset α) : a ∈ mergeSet {a} s := by
  by_cases hi : (({a} : Finset α) ∩ s).Nonempty
  · obtain ⟨b, hb⟩ := hi
    rcases Finset.mem_inter.mp hb with ⟨hba, hbs⟩
    have hba' : b = a := Finset.mem_singleton.mp hba
    subst b
    have hne : (({a} : Finset α) ∩ s).Nonempty :=
      ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self a, hbs⟩⟩
    simp [mergeSet, hne, hbs]
  · simp [mergeSet, hi]

/-- Exposing a leaf at the root makes its state a Fitch-optimal root state. -/
theorem rootings_leaf_exposed (t outside : Tree α) (a : α) (ha : a ∈ leafStates t) :
    ∃ w ∈ rootings t outside, a ∈ (fitch w).states := by
  induction t generalizing outside with
  | leaf b =>
      have hab : a = b := Finset.mem_singleton.mp ha
      subst a
      refine ⟨.fork (.leaf b) outside, rootings_base _ _, ?_⟩
      exact mergeSet_single_mem b (fitch outside).states
  | fork l r hl hr =>
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨w, hw, hwa⟩ := hl (.fork r outside) ha
        exact ⟨w, List.mem_cons_of_mem _ (List.mem_append_left _ hw), hwa⟩
      · obtain ⟨w, hw, hwa⟩ := hr (.fork l outside) ha
        exact ⟨w, List.mem_cons_of_mem _ (List.mem_append_right _ hw), hwa⟩

theorem allRootings_leaf_exposed (l r : Tree α) (a : α)
    (ha : a ∈ leafStates (.fork l r)) :
    ∃ w ∈ allRootings l r, a ∈ (fitch w).states := by
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨w, hw, hwa⟩ := rootings_leaf_exposed l r a ha
    exact ⟨w, List.mem_append_left _ hw, hwa⟩
  · obtain ⟨w, hw, hwa⟩ := rootings_leaf_exposed r l a ha
    rw [rootings_decompose r l, List.mem_cons] at hw
    rcases hw with hw | hw
    · subst w
      refine ⟨.fork l r, allRootings_base l r, ?_⟩
      simpa only [fitch, join_comm (fitch r) (fitch l)] using hwa
    · exact ⟨w, List.mem_append_right _ hw, hwa⟩

theorem stem_pairLower_decomposition (zero : α) (t : Tree α) :
    stemCost zero t = pairLower zero t + flexiblePenalty zero t := by
  by_cases h : zero ∈ leafStates t
  · simp [stemCost, response, pairLower, flexiblePenalty, miss, h]
  · have hf : zero ∉ (fitch t).states := fun hs => h (fitch_states_subset t hs)
    simp [stemCost, response, pairLower, flexiblePenalty, miss, h, hf]

theorem flexiblePenalty_le_one (zero : α) (t : Tree α) :
    flexiblePenalty zero t ≤ 1 := by
  unfold flexiblePenalty
  split_ifs
  · exact miss_le_one _ _
  · omega

theorem flexiblePenalty_eq_zero_iff (zero : α) (t : Tree α) :
    flexiblePenalty zero t = 0 ↔
      (zero ∈ leafStates t → zero ∈ (fitch t).states) := by
  by_cases h : zero ∈ leafStates t
  · simp [flexiblePenalty, h, miss]
  · simp [flexiblePenalty, h]

theorem pairLower_invariant (zero : α) (l r w : Tree α)
    (hw : w ∈ allRootings l r) :
    pairLower zero w = pairLower zero (.fork l r) := by
  simp only [pairLower, allRootings_score l r w hw, allRootings_leafStates l r w hw]

/-- Exact single-pair optimum: the unrooted score, plus one iff no leaf has the zero state. -/
theorem individual_root_minimum (zero : α) (l r : Tree α) :
    (∀ w ∈ allRootings l r, pairLower zero (.fork l r) ≤ stemCost zero w) ∧
    ∃ w ∈ allRootings l r, stemCost zero w = pairLower zero (.fork l r) := by
  constructor
  · intro w hw
    rw [stem_pairLower_decomposition, pairLower_invariant zero l r w hw]
    exact Nat.le_add_right _ _
  · by_cases hz : zero ∈ leafStates (.fork l r)
    · obtain ⟨w, hw, hzw⟩ := allRootings_leaf_exposed l r zero hz
      refine ⟨w, hw, ?_⟩
      have hp := allRootings_score l r w hw
      simp [stemCost, response, pairLower, miss, hz, hzw, hp]
    · refine ⟨.fork l r, allRootings_base l r, ?_⟩
      rw [stem_pairLower_decomposition]
      simp [flexiblePenalty, hz]

theorem root_cost_bounds (zero : α) (l r w : Tree α) (hw : w ∈ allRootings l r) :
    pairLower zero (.fork l r) ≤ stemCost zero w ∧
    stemCost zero w ≤ pairLower zero (.fork l r) + 1 := by
  have h := flexiblePenalty_le_one zero w
  rw [stem_pairLower_decomposition, pairLower_invariant zero l r w hw]
  omega

theorem quartet_pair_one :
    (allRootings quartetLeft quartetRight).map
      (fun t => stemCost (0 : Fin 2) (t.map (singletonZero 0))) = [2, 1, 2, 2, 2] := by
  decide

theorem quartet_pair_two :
    (allRootings quartetLeft quartetRight).map
      (fun t => stemCost (0 : Fin 2) (t.map (singletonZero 1))) = [2, 2, 1, 2, 2] := by
  decide

/-- A single source type of mass two and two target types of mass one. -/
theorem common_root_obstruction :
    (allRootings quartetLeft quartetRight).map
      (fun t => stemCost (0 : Fin 2) (t.map (singletonZero 0)) +
        stemCost (0 : Fin 2) (t.map (singletonZero 1))) = [4, 3, 3, 4, 4] ∧
    pairLower (0 : Fin 2) (quartet.map (singletonZero 0)) +
      pairLower (0 : Fin 2) (quartet.map (singletonZero 1)) = 2 := by
  decide

/-- Replication makes the full-mass root-sensitivity bound sharp at every scale. -/
theorem sharp_sensitivity (mass : ℕ) :
    (allRootings quartetLeft quartetRight).map
      (fun t => mass * stemCost (0 : Fin 2) (t.map (singletonZero 0))) =
      [2 * mass, mass, 2 * mass, 2 * mass, 2 * mass] := by
  have h := congrArg (List.map (fun x : ℕ => mass * x)) quartet_pair_one
  simpa [List.map_map, Function.comp_def, Nat.mul_comm] using h

end AllRootMisfits
