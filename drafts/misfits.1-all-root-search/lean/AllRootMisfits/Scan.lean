module

public import AllRootMisfits.Fitch

@[expose] public section
namespace AllRootMisfits
variable {α : Type*} [DecidableEq α]

theorem cached_compile (t : Tree α) : cachedSummary (compileTree t) = fitch t := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr =>
      change join (cachedSummary (compileTree l)) (cachedSummary (compileTree r)) =
        join (fitch l) (fitch r)
      rw [hl, hr]

theorem scan_compile (zero : α) (t outside : Tree α) :
    scan zero (compileTree t) (fitch outside) =
      (rootings t outside).map (stemCost zero) := by
  induction t generalizing outside with
  | leaf a => rfl
  | fork l r hl hr =>
      simp only [compileTree, scan, cached_compile, rootings, List.map_cons, List.map_append]
      have hleft := hl (.fork r outside)
      have hright := hr (.fork l outside)
      simp only [fitch] at hleft hright
      rw [hleft, hright]
      rfl

/-- The cached two-pass computation equals literal evaluation at every root. -/
theorem allScores_correct (zero : α) (l r : Tree α) :
    allScores zero l r = (allRootings l r).map (stemCost zero) := by
  simp only [allScores, cached_compile, scan_compile, allRootings, List.map_append,
    List.map_tail]

theorem rootings_decompose (t outside : Tree α) :
    rootings t outside = .fork t outside :: (rootings t outside).tail := by
  cases t <;> rfl

theorem rootings_base (t outside : Tree α) : .fork t outside ∈ rootings t outside := by
  cases t <;> simp [rootings]

theorem allRootings_base (l r : Tree α) : .fork l r ∈ allRootings l r :=
  List.mem_append_left _ (rootings_base l r)

theorem allRootings_cons (l r : Tree α) :
    allRootings l r = .fork l r :: ((rootings l r).tail ++ (rootings r l).tail) := by
  cases l <;> rfl

theorem rootings_score (t outside w : Tree α) (hw : w ∈ rootings t outside) :
    (fitch w).score = (join (fitch t) (fitch outside)).score := by
  induction t generalizing outside with
  | leaf a =>
      have : w = .fork (.leaf a) outside := by simpa [rootings] using hw
      subst w
      rfl
  | fork l r hl hr =>
      rcases List.mem_cons.mp hw with hw | hw
      · subst w; rfl
      · rcases List.mem_append.mp hw with hw | hw
        · exact (hl (.fork r outside) hw).trans
            (join_score_assoc (fitch l) (fitch r) (fitch outside)).symm
        · calc
            (fitch w).score = (join (fitch r) (join (fitch l) (fitch outside))).score :=
              hr (.fork l outside) hw
            _ = (join (join (fitch r) (fitch l)) (fitch outside)).score :=
              (join_score_assoc _ _ _).symm
            _ = (join (fitch (.fork l r)) (fitch outside)).score := by
              rw [join_comm (fitch r) (fitch l)]; rfl

theorem allRootings_score (l r w : Tree α) (hw : w ∈ allRootings l r) :
    (fitch w).score = (fitch (.fork l r)).score := by
  rcases List.mem_append.mp hw with hw | hw
  · exact rootings_score l r w hw
  · have h := rootings_score r l w (List.mem_of_mem_tail hw)
    simpa only [fitch, join_comm (fitch r) (fitch l)] using h

theorem rootings_leafStates (t outside w : Tree α) (hw : w ∈ rootings t outside) :
    leafStates w = leafStates t ∪ leafStates outside := by
  induction t generalizing outside with
  | leaf a =>
      have : w = .fork (.leaf a) outside := by simpa [rootings] using hw
      subst w; rfl
  | fork l r hl hr =>
      rcases List.mem_cons.mp hw with hw | hw
      · subst w; rfl
      · rcases List.mem_append.mp hw with hw | hw
        · rw [hl (.fork r outside) hw]
          simp [leafStates, Finset.union_assoc]
        · rw [hr (.fork l outside) hw]
          simp [leafStates, Finset.union_assoc, Finset.union_comm, Finset.union_left_comm]

theorem allRootings_leafStates (l r w : Tree α) (hw : w ∈ allRootings l r) :
    leafStates w = leafStates (.fork l r) := by
  rcases List.mem_append.mp hw with hw | hw
  · exact rootings_leafStates l r w hw
  · simpa [leafStates, Finset.union_comm] using
      rootings_leafStates r l w (List.mem_of_mem_tail hw)

theorem rootings_map {β : Type*} (f : α → β) (t outside : Tree α) :
    rootings (t.map f) (outside.map f) = (rootings t outside).map (Tree.map f) := by
  induction t generalizing outside with
  | leaf a => rfl
  | fork l r hl hr =>
      simp only [Tree.map, rootings, List.map_cons, List.map_append]
      have hleft := hl (.fork r outside)
      have hright := hr (.fork l outside)
      simp only [Tree.map] at hleft hright
      rw [hleft, hright]

theorem allRootings_map {β : Type*} (f : α → β) (l r : Tree α) :
    allRootings (l.map f) (r.map f) = (allRootings l r).map (Tree.map f) := by
  simp [allRootings, rootings_map, List.map_tail]

theorem nodeCount_leafCount (t : Tree α) : nodeCount t + 1 = 2 * leafCount t := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr => simp only [nodeCount, leafCount]; omega

theorem nodeCount_pos (t : Tree α) : 0 < nodeCount t := by
  cases t <;> simp [nodeCount]

theorem rootings_length (t outside : Tree α) : (rootings t outside).length = nodeCount t := by
  induction t generalizing outside with
  | leaf a => rfl
  | fork l r hl hr => simp [rootings, nodeCount, hl, hr, Nat.add_comm]

/-- There are exactly 2n-3 candidate edges, including pendant edges. -/
theorem allRootings_length (l r : Tree α) :
    (allRootings l r).length + 3 = 2 * (leafCount l + leafCount r) := by
  have hl := nodeCount_leafCount l
  have hr := nodeCount_leafCount r
  have hp := nodeCount_pos r
  simp only [allRootings, List.length_append, List.length_tail, rootings_length]
  omega

theorem buildWork_count (t : Tree α) : buildWork t + 1 = leafCount t := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr => simp only [buildWork, leafCount]; omega

theorem scanWork_count (t : Tree α) : scanWork t + 3 = 4 * leafCount t := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr => simp only [scanWork, leafCount]; omega

/-- Exact number of binary-summary merges in both passes, including the one dropped root. -/
theorem totalWork_count (l r : Tree α) :
    totalWork l r + 8 = 5 * (leafCount l + leafCount r) := by
  have h1 := buildWork_count l
  have h2 := buildWork_count r
  have h3 := scanWork_count l
  have h4 := scanWork_count r
  unfold totalWork
  omega

end AllRootMisfits
