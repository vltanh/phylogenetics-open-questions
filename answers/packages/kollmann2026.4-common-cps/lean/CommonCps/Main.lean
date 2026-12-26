module

public import CommonCps.Defs
import all CommonCps.Defs

public section

namespace CommonCps

private theorem parent_arc {N : Network} {u v : ℕ} (h : u ∈ N.parents v) :
    (u, v) ∈ N.arcs := by
  obtain ⟨⟨a, b⟩, hab, hu⟩ := Finset.mem_image.mp h
  have hy := (Finset.mem_filter.mp hab).2
  change a = u at hu
  change b = v at hy
  simpa [hu, hy] using (Finset.mem_filter.mp hab).1

private theorem suppress_card_le (fuel : ℕ) (N : Network) :
    (Network.suppress fuel N).arcs.card ≤ N.arcs.card := by
  induction fuel generalizing N with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Network.suppress]
    dsimp only
    split
    · apply (ih _).trans
      exact Finset.card_erase_le
    · split
      · apply (ih _).trans
        dsimp only
        rename_i hv
        let unary := N.nodes.filter fun v => N.inDegree v = 1 ∧ N.outDegree v = 1
        let v := unary.max' hv
        have hdegrees : N.inDegree v = 1 ∧ N.outDegree v = 1 :=
          (Finset.mem_filter.mp (Finset.max'_mem unary hv)).2
        let u := (N.parents v).max' (Finset.card_pos.mp (by
          change 0 < N.inDegree v
          rw [hdegrees.1]
          decide))
        let w := (N.children v).max' (Finset.card_pos.mp (by
          change 0 < N.outDegree v
          rw [hdegrees.2]
          decide))
        change (insert (u, w) ((N.arcs.erase (u, v)).erase (v, w))).card ≤ _
        have incoming : (u, v) ∈ N.arcs := parent_arc (Finset.max'_mem _ _)
        have removes := Finset.card_erase_lt_of_mem incoming
        have erases : ((N.arcs.erase (u, v)).erase (v, w)).card ≤
            (N.arcs.erase (u, v)).card := Finset.card_erase_le
        have adds := Finset.card_insert_le (a := (u, w)) (s := (N.arcs.erase (u, v)).erase (v, w))
        omega
      · exact le_rfl

private theorem rawPick_card_lt (N : Network) (p : Pair) (effective : N.rawPick p ≠ N) :
    (N.rawPick p).arcs.card < N.arcs.card := by
  rcases p with ⟨x, y⟩
  rw [Network.rawPick] at effective ⊢
  split
  · rename_i bad
    rw [ite_eq_left bad] at effective
    exact (effective rfl).elim
  · rename_i good
    rw [ite_eq_right good] at effective
    dsimp only at effective ⊢
    split
    case isFalse hx =>
      simp [hx] at effective
    case isTrue hx =>
      split
      case isFalse hy =>
        simp [hx, hy] at effective
      case isTrue hy =>
        split
        case isTrue same =>
          apply (suppress_card_le _ _).trans_lt
          apply Finset.card_erase_lt_of_mem
          exact parent_arc (Finset.max'_mem _ _)
        case isFalse different =>
          split
          case isTrue reticulate =>
            exact (suppress_card_le _ _).trans_lt (Finset.card_erase_lt_of_mem reticulate.2)
          case isFalse noReticulate =>
            simp only [dite_eq_left hx, dite_eq_left hy, ite_eq_right different,
              ite_eq_right noReticulate] at effective
            exact (effective rfl).elim

/-- Every genuine raw reduction decreases the arc count, so the size test preserves all picks. -/
theorem pick_eq_raw_pick (N : Network) (p : Pair) : N.pick p = N.rawPick p := by
  by_cases same : N.rawPick p = N
  · simp [Network.pick, same]
  · have smaller := rawPick_card_lt N p same
    simp [Network.pick, smaller]

private theorem pick_card_lt (N : Network) (p : Pair) (effective : N.pick p ≠ N) :
    (N.pick p).arcs.card < N.arcs.card := by
  rw [pick_eq_raw_pick] at effective ⊢
  exact rawPick_card_lt N p effective

private theorem pick_mem_product (N : Network) (p : Pair) (effective : N.pick p ≠ N) :
    p ∈ N.leaves.product N.leaves := by
  rcases p with ⟨x, y⟩
  apply Finset.mem_product.mpr
  by_contra outside
  have bad : x = y ∨ x ∉ N.leaves ∨ y ∉ N.leaves := by tauto
  have unchanged : N.rawPick (x, y) = N := by simp [Network.rawPick, bad]
  exact effective (by simp [Network.pick, unchanged])

theorem common_search_complete (fuel : ℕ) (N T : Network) (S : List Pair)
    (bound : N.arcs.card ≤ fuel) (effective : Effective N S)
    (reduceN : (N.reduce S).arcs = ∅) (reduceT : (T.reduce S).arcs = ∅) :
    HasEffectiveCommonPath fuel N T := by
  induction S generalizing fuel N T with
  | nil =>
    cases fuel
    · exact ⟨reduceN, reduceT⟩
    · exact Or.inl ⟨reduceN, reduceT⟩
  | cons p tail ih =>
    obtain ⟨picked, rest⟩ := effective
    have fewer := pick_card_lt N p picked
    cases fuel with
    | zero => omega
    | succ n =>
      exact Or.inr ⟨p, pick_mem_product N p picked, picked,
        ih n (N.pick p) (T.pick p) (by omega) rest reduceN reduceT⟩

theorem no_common_minimal_of_search_failure (N T : Network)
    (failed : ¬ HasEffectiveCommonPath N.arcs.card N T) : ¬ CommonMinimal N T := by
  rintro ⟨S, ⟨_, hN, hT⟩, he⟩
  exact failed (common_search_complete N.arcs.card N T S le_rfl he hN hT)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem spine_concrete_search_failure :
    ¬ HasEffectiveCommonPath (spineWitness 3).arcs.card (spineWitness 3) (spineTarget 3) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem normal_concrete_search_failure :
    ¬ HasEffectiveCommonPath normalWitness.arcs.card normalWitness normalTarget := by
  decide +kernel

theorem spine_concrete_no_common_minimal : ¬ CommonMinimal (spineWitness 3) (spineTarget 3) := by
  exact no_common_minimal_of_search_failure _ _ spine_concrete_search_failure

theorem normal_concrete_no_common_minimal : ¬ CommonMinimal normalWitness normalTarget := by
  exact no_common_minimal_of_search_failure _ _ normal_concrete_search_failure

end CommonCps
