import GroupAffine.Defs

open scoped BigOperators

namespace GroupAffineChallenge

theorem projected_cost_ignores_double_gaps {α : Type} (sub : α → α → ℤ) (b a : ℕ)
    (mode : Mode) (cells : List (Option α × Option α)) :
    pairScore sub b a mode cells = pairScore sub b a mode (unsilenced cells) := by
  induction cells generalizing mode with
  | nil => rfl
  | cons cell tail ih =>
    have filtered : unsilenced (cell :: tail) =
        if (visibleMode cell).isSome then cell :: unsilenced tail else unsilenced tail := by
      unfold unsilenced
      rw [List.filter_cons]
    rw [filtered]
    rcases cell with ⟨left, right⟩
    cases left <;> cases right <;>
      simp [visibleMode, charge, pairScore, ih]

private def retainGroups {k : ℕ} (g h : Fin k) (move : Move k) : Move k :=
  move.filter (fun t => t = g ∨ t = h)

private theorem restrict_cons {k : ℕ} (g h : Fin k) (move : Move k) (moves : List (Move k)) :
    restrictMoves g h (move :: moves) =
      if (retainGroups g h move).Nonempty then
        retainGroups g h move :: restrictMoves g h moves else restrictMoves g h moves := by
  change List.filter (fun batch => decide batch.Nonempty)
      (retainGroups g h move :: moves.map (retainGroups g h)) = _
  rw [List.filter_cons]
  simp only [decide_eq_true_eq]
  rfl

private theorem retain_mem_left {k : ℕ} (g h : Fin k) (move : Move k) :
    g ∈ retainGroups g h move ↔ g ∈ move := by simp [retainGroups]

private theorem retain_mem_right {k : ℕ} (g h : Fin k) (move : Move k) :
    h ∈ retainGroups g h move ↔ h ∈ move := by simp [retainGroups]

private theorem retained_member {k : ℕ} {g h : Fin k} {move : Move k} {t : Fin k}
    (ht : t ∈ retainGroups g h move) : t ∈ move ∧ (t = g ∨ t = h) :=
  Finset.mem_filter.mp ht

private theorem restricted_fixed {k : ℕ} (g h : Fin k) (moves : List (Move k)) :
    restrictMoves g h (restrictMoves g h moves) = restrictMoves g h moves := by
  induction moves with
  | nil => rfl
  | cons move moves ih =>
    have idem : retainGroups g h (retainGroups g h move) = retainGroups g h move := by
      ext t
      simp [retainGroups]
    rw [restrict_cons]
    split
    · rw [restrict_cons, idem, if_pos ‹(retainGroups g h move).Nonempty›, ih]
    · exact ih

private theorem restricted_legal {k : ℕ} (length x y : Coordinate k) (g h : Fin k)
    (moves : List (Move k)) (legal : validFrom length x moves)
    (left : x g = y g) (right : x h = y h) :
    validFrom length y (restrictMoves g h moves) ∧
      consume x moves g = consume y (restrictMoves g h moves) g ∧
      consume x moves h = consume y (restrictMoves g h moves) h := by
  induction moves generalizing x y with
  | nil => exact ⟨trivial, left, right⟩
  | cons move rest ih =>
    obtain ⟨_, within, tail⟩ := legal
    rw [restrict_cons]
    split
    · rename_i live
      have left' : advance x move g = advance y (retainGroups g h move) g := by
        simp [advance, left, retain_mem_left]
      have right' : advance x move h = advance y (retainGroups g h move) h := by
        simp [advance, right, retain_mem_right]
      obtain ⟨ok, finishLeft, finishRight⟩ := ih _ _ tail left' right'
      refine ⟨⟨live, ?_, ok⟩, finishLeft, finishRight⟩
      intro i hi
      obtain ⟨hm, here | here⟩ := retained_member hi
      · subst i
        exact left ▸ within g hm
      · subst i
        exact right ▸ within h hm
    · rename_i empty
      have leftAbsent : g ∉ move := fun mem => empty ⟨g, (retain_mem_left g h move).2 mem⟩
      have rightAbsent : h ∉ move := fun mem => empty ⟨h, (retain_mem_right g h move).2 mem⟩
      exact ih _ _ tail (by simp [advance, left, leftAbsent]) (by simp [advance, right, rightAbsent])

private theorem restricted_complete {k : ℕ} (length x : Coordinate k) (moves : List (Move k))
    (legal : validFrom length x moves) (complete : consume x moves = length) (g h : Fin k) :
    pairComplete length x g h (restrictMoves g h moves) := by
  obtain ⟨ok, left, right⟩ := restricted_legal length x x g h moves legal rfl rfl
  exact ⟨ok, (restricted_fixed g h moves).symm, left.symm.trans (congrFun complete g),
    right.symm.trans (congrFun complete h)⟩

private theorem restricted_cells {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (i j : Fin r) (g h : Fin k) (hi : profiles.owner i = g) (hj : profiles.owner j = h)
    (x y : Coordinate k) (moves : List (Move k)) (left : x g = y g) (right : x h = y h) :
    unsilenced (cellsOf i j (realize profiles x moves)) =
      unsilenced (cellsOf i j (realize profiles y (restrictMoves g h moves))) := by
  induction moves generalizing x y with
  | nil => rfl
  | cons move rest ih =>
    rw [restrict_cons]
    split
    · have left' : advance x move g = advance y (retainGroups g h move) g := by
        simp [advance, left, retain_mem_left]
      have right' : advance x move h = advance y (retainGroups g h move) h := by
        simp [advance, right, retain_mem_right]
      have cells : (fixedColumn profiles x move i, fixedColumn profiles x move j) =
          (fixedColumn profiles y (retainGroups g h move) i,
            fixedColumn profiles y (retainGroups g h move) j) := by
        simp [fixedColumn, hi, hj, left, right, retain_mem_left, retain_mem_right]
      simp only [realize, cellsOf, List.map_cons, unsilenced, List.filter_cons]
      rw [cells]
      rw [show (List.map (fun col => (col i, col j)) (realize profiles (advance x move) rest)).filter
            (fun c => (visibleMode c).isSome) = _ from ih _ _ left' right']
      rfl
    · rename_i empty
      have leftAbsent : g ∉ move := fun mem => empty ⟨g, (retain_mem_left g h move).2 mem⟩
      have rightAbsent : h ∉ move := fun mem => empty ⟨h, (retain_mem_right g h move).2 mem⟩
      simpa [realize, cellsOf, unsilenced, fixedColumn, hi, hj, leftAbsent, rightAbsent,
        visibleMode] using ih (advance x move) y
          (by simp [advance, left, leftAbsent]) (by simp [advance, right, rightAbsent])

private theorem fixed_history_projection {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (history moves : List (Move k)) (g h : Fin k) :
    groupedTail profiles costs x history moves g h =
      groupedTail profiles costs x history (restrictMoves g h moves) g h := by
  unfold groupedTail
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i owner
    dsimp only [rowTail]
    let start := compareTimes (historyTime profiles x history i) (historyTime profiles x history j)
    apply congrArg (fun n : ℤ => (costs.weight i j : ℤ) * n)
    calc
      _ = pairScore costs.substitution costs.opening costs.extension start
          (unsilenced (cellsOf i j (realize profiles x moves))) :=
        projected_cost_ignores_double_gaps _ _ _ _ _
      _ = pairScore costs.substitution costs.opening costs.extension start
          (unsilenced (cellsOf i j (realize profiles x (restrictMoves g h moves)))) :=
        congrArg _ (restricted_cells profiles i j g h owner.1 owner.2 x x moves rfl rfl)
      _ = _ := (projected_cost_ignores_double_gaps _ _ _ _ _).symm
  · rfl

private theorem consume_cons {k : ℕ} (z : Coordinate k) (move : Move k) (rest : List (Move k)) :
    consume z (move :: rest) = consume (advance z move) rest := rfl

private theorem consume_append {k : ℕ} (z : Coordinate k) (p q : List (Move k)) :
    consume z (p ++ q) = consume (consume z p) q := List.foldl_append

private theorem legal_append {k : ℕ} (length z : Coordinate k) (p q : List (Move k)) :
    validFrom length z (p ++ q) ↔
      validFrom length z p ∧ validFrom length (consume z p) q := by
  induction p generalizing z with
  | nil => simp [validFrom, consume]
  | cons move p ih => simp [validFrom, consume_cons, ih, and_assoc]

private theorem consume_ge {k : ℕ} (z : Coordinate k) (moves : List (Move k)) (g : Fin k) :
    z g ≤ consume z moves g := by
  induction moves generalizing z with
  | nil => exact le_rfl
  | cons move rest ih =>
    exact (by simp [advance] : z g ≤ advance z move g).trans (ih _)

private def stepKeys {k : ℕ} (g : Fin k) (steps : List (Coordinate k × Move k)) : List ℕ :=
  steps.filterMap (fun step => if g ∈ step.2 then some (step.1 g) else none)

private theorem stepKeys_range {k : ℕ} (z : Coordinate k) (moves : List (Move k)) (g : Fin k) :
    stepKeys g (placedMoves z moves) = List.range' (z g + 1) (consume z moves g - z g) := by
  induction moves generalizing z with
  | nil => simp [stepKeys, placedMoves, consume]
  | cons move rest ih =>
    simp only [placedMoves, stepKeys, List.filterMap_cons]
    have tail := ih (advance z move)
    unfold stepKeys at tail
    rw [consume_cons, tail]
    by_cases selected : g ∈ move
    · have self : advance z move g = z g + 1 := by simp [advance, selected]
      have lower := consume_ge (advance z move) rest g
      rw [self] at lower ⊢
      have width : consume (advance z move) rest g - z g =
          (consume (advance z move) rest g - (z g + 1)) + 1 := by omega
      rw [width, List.range'_succ]
      simp [selected]
    · have self : advance z move g = z g := by simp [advance, selected]
      simp [selected, self]

private def liveBatch {k : ℕ} (keys : Fin k → Finset ℕ) (step : Coordinate k × Move k) : Move k :=
  step.2.filter (fun g => step.1 g ∈ keys g)

private def compressSteps {k : ℕ} (keys : Fin k → Finset ℕ) (steps : List (Coordinate k × Move k)) :
    List (Move k) :=
  steps.filterMap fun step => if (liveBatch keys step).Nonempty then some (liveBatch keys step) else none

private theorem liveHistory_compress {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (x : Coordinate k) (moves : List (Move k)) :
    liveHistory profiles x moves =
      compressSteps (liveKeys profiles x) (placedMoves (zeroCoordinate k) moves) := by
  unfold liveHistory
  generalize placedMoves (zeroCoordinate k) moves = steps
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    change ((liveBatch (liveKeys profiles x) step :: rest.map (liveBatch (liveKeys profiles x))).filter
      (fun batch => decide batch.Nonempty)) = _
    rw [List.filter_cons]
    unfold compressSteps
    rw [List.filterMap_cons]
    change ((rest.map (liveBatch (liveKeys profiles x))).filter
      (fun batch => decide batch.Nonempty)) = compressSteps (liveKeys profiles x) rest at ih
    unfold compressSteps at ih
    by_cases kept : (liveBatch (liveKeys profiles x) step).Nonempty <;> simp [kept, ih]

private theorem placed_append {k : ℕ} (z : Coordinate k) (p q : List (Move k)) :
    placedMoves z (p ++ q) = placedMoves z p ++ placedMoves (consume z p) q := by
  induction p generalizing z with
  | nil => rfl
  | cons move p ih => simp [placedMoves, consume_cons, ih]

private theorem compressed_count {k : ℕ} (keys : Fin k → Finset ℕ)
    (steps : List (Coordinate k × Move k)) (g : Fin k) :
    occurrences (compressSteps keys steps) g =
      ((stepKeys g steps).filter (fun n => decide (n ∈ keys g))).length := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    unfold compressSteps stepKeys
    rw [List.filterMap_cons, List.filterMap_cons]
    have membership : g ∈ liveBatch keys step ↔ g ∈ step.2 ∧ step.1 g ∈ keys g :=
      Finset.mem_filter
    unfold occurrences at ih ⊢
    unfold compressSteps stepKeys at ih
    by_cases moved : g ∈ step.2 <;> by_cases marked : step.1 g ∈ keys g
    · have kept : (liveBatch keys step).Nonempty := ⟨g, membership.mpr ⟨moved, marked⟩⟩
      simp [moved, marked, kept, membership, ih]
    all_goals
      by_cases kept : (liveBatch keys step).Nonempty <;> simp [moved, marked, kept, membership, ih]

private theorem liveKey_bounds {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (x : Coordinate k) (g : Fin k) {n : ℕ} (key : n ∈ liveKeys profiles x g) :
    0 < n ∧ n ≤ x g := by
  obtain ⟨nonzero, comesFrom⟩ := Finset.mem_erase.mp key
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp comesFrom
  refine ⟨Nat.pos_of_ne_zero nonzero, ?_⟩
  unfold lastLocal
  cases found : (List.range (x g)).reverse.find? (fun n => (letterAt profiles g i n).isSome) with
  | none => simp
  | some c =>
    have inside := List.mem_of_find?_eq_some found
    rw [List.mem_reverse, List.mem_range] at inside
    simpa using Nat.succ_le_of_lt inside

private def remainingKeys {k : ℕ} (keys : Fin k → Finset ℕ) (z : Coordinate k) (g : Fin k) :
    Finset ℕ := (keys g).filter (fun n => z g < n)

private theorem filtered_range_card {s : Finset ℕ} {a b : ℕ} (order : a ≤ b)
    (upper : ∀ n ∈ s, n ≤ b) :
    ((List.range' (a + 1) (b - a)).filter (fun n => decide (n ∈ s))).length =
      (s.filter (fun n => a < n)).card := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range')]
  congr 1
  ext n
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter, List.mem_range'_1]
  have top : a + 1 + (b - a) = b + 1 := by omega
  rw [top]
  exact ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨⟨by omega, by have := upper n h.1; omega⟩, h.1⟩⟩

private theorem compressed_between_card {k : ℕ} (keys : Fin k → Finset ℕ) (z : Coordinate k)
    (moves : List (Move k)) (g : Fin k) (upper : ∀ n ∈ keys g, n ≤ consume z moves g) :
    occurrences (compressSteps keys (placedMoves z moves)) g = (remainingKeys keys z g).card := by
  rw [compressed_count, stepKeys_range, filtered_range_card (consume_ge z moves g) upper]
  rfl

private theorem compressed_nonempty {k : ℕ} (keys : Fin k → Finset ℕ)
    (steps : List (Coordinate k × Move k)) :
    ∀ batch ∈ compressSteps keys steps, batch.Nonempty := by
  intro batch mem
  obtain ⟨step, _, eq⟩ := List.mem_filterMap.mp mem
  by_cases yes : (liveBatch keys step).Nonempty
  · simp [yes] at eq
    exact eq ▸ yes
  · simp [yes] at eq

private theorem compressed_eq_nil_of_counts {k : ℕ} (history : List (Move k))
    (nonempty : ∀ batch ∈ history, batch.Nonempty) (counts : ∀ g, occurrences history g = 0) :
    history = [] := by
  cases history with
  | nil => rfl
  | cons batch history =>
    obtain ⟨g, mem⟩ := nonempty batch (by simp)
    simpa [occurrences, List.filter_cons, mem] using counts g

private theorem occurrences_cons {k : ℕ} (batch : Move k) (history : List (Move k)) (g : Fin k) :
    occurrences (batch :: history) g = occurrences history g + if g ∈ batch then 1 else 0 := by
  by_cases mem : g ∈ batch <;> simp [occurrences, List.filter_cons, mem]

private theorem path_between {k : ℕ} (length z finish : Coordinate k) (fromZ : ∀ g, z g ≤ finish g)
    (within : ∀ g, finish g ≤ length g) :
    ∃ moves, validFrom length z moves ∧ consume z moves = finish := by
  let measure (w : Coordinate k) := ∑ g, (finish g - w g)
  suffices claim : ∀ n w, measure w = n → (∀ g, w g ≤ finish g) →
      ∃ moves, validFrom length w moves ∧ consume w moves = finish from
    claim _ z rfl fromZ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w size below
    by_cases complete : w = finish
    · exact ⟨[], trivial, complete⟩
    · have different : ∃ g, w g < finish g := by
        by_contra! equal
        exact complete (funext fun g => le_antisymm (below g) (equal g))
      obtain ⟨g, strict⟩ := different
      let next := advance w {g}
      have above : ∀ h, w h ≤ next h := by intro h; simp [next, advance]
      have under : ∀ h, next h ≤ finish h := by
        intro h
        by_cases eq : h = g
        · simpa [next, advance, eq] using Nat.succ_le_of_lt strict
        · simpa [next, advance, eq] using below h
      have drop : measure next < n := by
        rw [← size]
        apply Finset.sum_lt_sum
        · intro h _
          exact Nat.sub_le_sub_left (above h) _
        · refine ⟨g, Finset.mem_univ _, ?_⟩
          have nextG : next g = w g + 1 := by simp [next, advance]
          rw [nextG]
          omega
      obtain ⟨rest, legal, endAt⟩ := ih _ drop next rfl under
      refine ⟨{g} :: rest, ⟨by simp, ?_, legal⟩, endAt⟩
      intro h mem
      simp only [Finset.mem_singleton] at mem
      subst h
      exact strict.trans_le (within g)

/-- Realize the requested batches by advancing to just before the next live key of each
selected group, then advancing the selected groups together. -/
private theorem realize_history {k : ℕ} (length finish : Coordinate k) (keys : Fin k → Finset ℕ)
    (upper : ∀ g n, n ∈ keys g → n ≤ finish g) (within : ∀ g, finish g ≤ length g)
    (history : List (Move k)) (nonempty : ∀ batch ∈ history, batch.Nonempty)
    (z : Coordinate k) (under : ∀ g, z g ≤ finish g)
    (counts : ∀ g, occurrences history g = (remainingKeys keys z g).card) :
    ∃ moves, validFrom length z moves ∧ consume z moves = finish ∧
      compressSteps keys (placedMoves z moves) = history := by
  induction history generalizing z with
  | nil =>
    obtain ⟨moves, legal, endAt⟩ := path_between length z finish under within
    refine ⟨moves, legal, endAt, compressed_eq_nil_of_counts _ (compressed_nonempty _ _) ?_⟩
    intro g
    rw [compressed_between_card keys z moves g (by simpa [endAt] using upper g)]
    exact (counts g).symm
  | cons batch rest ih =>
    have batchLive := nonempty batch (by simp)
    have available (g : Fin k) (mem : g ∈ batch) : (remainingKeys keys z g).Nonempty := by
      apply Finset.card_pos.mp
      rw [← counts g, occurrences_cons, if_pos mem]
      omega
    let pre : Coordinate k := fun g =>
      if mem : g ∈ batch then (remainingKeys keys z g).min' (available g mem) - 1 else z g
    have witness (g : Fin k) (mem : g ∈ batch) :
        (remainingKeys keys z g).min' (available g mem) ∈ remainingKeys keys z g :=
      Finset.min'_mem _ _
    have preStart (g : Fin k) : z g ≤ pre g := by
      by_cases mem : g ∈ batch
      · have above := (Finset.mem_filter.mp (witness g mem)).2
        simp only [pre, dif_pos mem]
        omega
      · simp [pre, mem]
    have preFinish (g : Fin k) : pre g ≤ finish g := by
      by_cases mem : g ∈ batch
      · have cap := upper g _ (Finset.mem_filter.mp (witness g mem)).1
        simp only [pre, dif_pos mem]
        omega
      · simpa [pre, mem] using under g
    obtain ⟨preMoves, preLegal, preEnd⟩ := path_between length z pre preStart
      (fun g => (preFinish g).trans (within g))
    have silent (g : Fin k) (n : ℕ) (selected : n ∈ keys g) (fromZ : z g < n) : pre g < n := by
      by_cases mem : g ∈ batch
      · have minLe := Finset.min'_le (remainingKeys keys z g) n (Finset.mem_filter.mpr ⟨selected, fromZ⟩)
        simp only [pre, dif_pos mem]
        omega
      · simpa [pre, mem] using fromZ
    have noRecorded : compressSteps keys (placedMoves z preMoves) = [] := by
      apply compressed_eq_nil_of_counts _ (compressed_nonempty _ _)
      intro g
      rw [compressed_count, stepKeys_range, preEnd]
      have noneAt : ((List.range' (z g + 1) (pre g - z g)).filter (fun n => decide (n ∈ keys g))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro n rangeMem
        rw [List.mem_range'_1] at rangeMem
        simp only [decide_eq_true_eq]
        intro marked
        have limit := silent g n marked (by omega)
        have greater := preStart g
        omega
      simp [noneAt]
    let next := advance pre batch
    have nextKey (g : Fin k) (mem : g ∈ batch) :
        next g = (remainingKeys keys z g).min' (available g mem) := by
      have above := (Finset.mem_filter.mp (witness g mem)).2
      simp only [next, advance, if_pos mem, pre, dif_pos mem]
      omega
    have edge : ∀ g ∈ batch, pre g < length g := by
      intro g mem
      have limit := upper g _ (Finset.mem_filter.mp (witness g mem)).1
      have above := (Finset.mem_filter.mp (witness g mem)).2
      have endBound := within g
      simp only [pre, dif_pos mem]
      omega
    have nextUnder (g : Fin k) : next g ≤ finish g := by
      by_cases mem : g ∈ batch
      · rw [nextKey g mem]
        exact upper g _ (Finset.mem_filter.mp (witness g mem)).1
      · simpa [next, advance, pre, mem] using under g
    have wholeBatch : liveBatch keys (next, batch) = batch := by
      ext g
      simp only [liveBatch, Finset.mem_filter]
      exact ⟨And.left, fun mem => ⟨mem, nextKey g mem ▸ (Finset.mem_filter.mp (witness g mem)).1⟩⟩
    have nextCounts (g : Fin k) : occurrences rest g = (remainingKeys keys next g).card := by
      have count := counts g
      rw [occurrences_cons] at count
      by_cases mem : g ∈ batch
      · let m := (remainingKeys keys z g).min' (available g mem)
        have erase : remainingKeys keys next g = (remainingKeys keys z g).erase m := by
          ext n
          have mNext : next g = m := nextKey g mem
          have mStart : z g < m := (Finset.mem_filter.mp (witness g mem)).2
          simp only [remainingKeys, Finset.mem_filter, Finset.mem_erase, mNext]
          exact ⟨fun h => ⟨by omega, h.1, by omega⟩, fun h => by
            have leMin : m ≤ n :=
              Finset.min'_le (remainingKeys keys z g) n (Finset.mem_filter.mpr h.2)
            exact ⟨h.2.1, by omega⟩⟩
        rw [erase, Finset.card_erase_of_mem (witness g mem)]
        simp only [if_pos mem] at count
        omega
      · have same : remainingKeys keys next g = remainingKeys keys z g := by
          simp [remainingKeys, next, advance, pre, mem]
        simpa [same, mem] using count
    obtain ⟨tail, tailLegal, endAt, tailHistory⟩ :=
      ih (fun m hm => nonempty m (List.mem_cons_of_mem _ hm)) next nextUnder nextCounts
    refine ⟨preMoves ++ batch :: tail, ?_, ?_, ?_⟩
    · rw [legal_append, preEnd]
      exact ⟨preLegal, batchLive, edge, tailLegal⟩
    · rwa [consume_append, preEnd, consume_cons]
    · rw [placed_append, preEnd]
      change compressSteps keys (placedMoves z preMoves ++ (next, batch) :: placedMoves next tail) = _
      unfold compressSteps at noRecorded tailHistory ⊢
      rw [List.filterMap_append, noRecorded, List.nil_append, List.filterMap_cons, wholeBatch,
        if_pos batchLive, tailHistory]

theorem exact_history_space {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (x : Coordinate k) (within : ∀ g, x g ≤ lengths profiles g) (history : List (Move k)) :
    (∃ moves, validFrom (lengths profiles) (zeroCoordinate k) moves ∧
      consume (zeroCoordinate k) moves = x ∧ liveHistory profiles x moves = history) ↔
    (∀ batch ∈ history, batch.Nonempty) ∧
      ∀ g, occurrences history g = (liveKeys profiles x g).card := by
  have keys (g : Fin k) (n : ℕ) (mem : n ∈ liveKeys profiles x g) := liveKey_bounds profiles x g mem
  have all (g : Fin k) : remainingKeys (liveKeys profiles x) (zeroCoordinate k) g = liveKeys profiles x g := by
    ext n
    change n ∈ (liveKeys profiles x g).filter (fun q => 0 < q) ↔ _
    rw [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun mem => (keys g n mem).1
  constructor
  · rintro ⟨moves, _, finish, rfl⟩
    rw [liveHistory_compress]
    refine ⟨compressed_nonempty _ _, fun g => ?_⟩
    rw [compressed_between_card _ _ _ g (by rw [finish]; exact fun n h => (keys g n h).2), all]
  · rintro ⟨nonempty, counts⟩
    obtain ⟨moves, legal, finish, compacted⟩ := realize_history (lengths profiles) x
      (liveKeys profiles x) (fun g n h => (keys g n h).2) within history nonempty (zeroCoordinate k)
      (fun g => Nat.zero_le _) (fun g => by rw [all]; exact counts g)
    exact ⟨moves, legal, finish, (liveHistory_compress _ _ _).trans compacted⟩

/-- The positive time of a ranked occurrence, with zero reserved for an absent event. -/
private def rankedTime {β : Type} (marked : β → Bool) (rank : ℕ) (xs : List β) : ℕ :=
  let times := (List.range xs.length).filter (fun n => ((xs[n]?).map marked).getD false)
  ((times[rank]?).map Nat.succ).getD 0

private def shiftTime (n : ℕ) : ℕ := if n = 0 then 0 else n + 1

private theorem shiftTime_mono (a b : ℕ) : shiftTime a < shiftTime b ↔ a < b := by
  unfold shiftTime
  split <;> split <;> omega

private theorem shiftTime_pos (n : ℕ) : 0 < shiftTime n ↔ 0 < n := by
  unfold shiftTime
  split <;> omega

private theorem shiftTime_eq_zero (n : ℕ) : shiftTime n = 0 ↔ n = 0 := by
  have := shiftTime_pos n
  omega

private theorem compareTimes_shift (a b : ℕ) :
    compareTimes (shiftTime a) (shiftTime b) = compareTimes a b := by
  simp [compareTimes, shiftTime_mono]

private theorem compareTimes_shift_right (n : ℕ) :
    compareTimes 1 (shiftTime n) = compareTimes 1 (if n = 0 then 0 else 2) := by
  unfold shiftTime compareTimes
  split <;> simp_all

private theorem compareTimes_shift_left (n : ℕ) :
    compareTimes (shiftTime n) 1 = compareTimes (if n = 0 then 0 else 2) 1 := by
  unfold shiftTime compareTimes
  split <;> simp_all

/-- `none` means the ranked occurrence is at the first position. -/
private def tailRank (marked : Bool) (rank : ℕ) : Option ℕ :=
  if marked then match rank with | 0 => none | q + 1 => some q else some rank

private theorem rankedTime_cons {β : Type} (marked : β → Bool) (rank : ℕ) (a : β) (xs : List β) :
    rankedTime marked rank (a :: xs) =
      ((tailRank (marked a) rank).map (fun q => shiftTime (rankedTime marked q xs))).getD 1 := by
  unfold rankedTime
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have predicate : ((fun n => (((a :: xs)[n]?).map marked).getD false) ∘ Nat.succ) =
      (fun n => ((xs[n]?).map marked).getD false) := by
    funext n
    rw [Function.comp_apply, List.getElem?_cons_succ]
  rw [predicate]
  simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some]
  have shifted (u : Option ℕ) :
      (u.map (Nat.succ ∘ Nat.succ)).getD 0 = shiftTime ((u.map Nat.succ).getD 0) := by
    cases u <;> simp [shiftTime]
  by_cases head : marked a = true <;> cases rank <;>
    simp [head, tailRank, List.getElem?_map, shifted]

private theorem rankedTime_compaction {β γ : Type} (transform : β → Option γ)
    (p q : β → Bool) (p' q' : γ → Bool) (a b : ℕ) (xs : List β)
    (preserve : ∀ u ∈ xs, p u = ((transform u).map p').getD false ∧
      q u = ((transform u).map q').getD false) :
    let ys := xs.filterMap transform
    (rankedTime p a xs = 0 ↔ rankedTime p' a ys = 0) ∧
    (rankedTime q b xs = 0 ↔ rankedTime q' b ys = 0) ∧
    compareTimes (rankedTime p a xs) (rankedTime q b xs) =
      compareTimes (rankedTime p' a ys) (rankedTime q' b ys) := by
  induction xs generalizing a b with
  | nil => simp [rankedTime]
  | cons u xs ih =>
    have head := preserve u (by simp)
    have tail : ∀ v ∈ xs, p v = ((transform v).map p').getD false ∧
        q v = ((transform v).map q').getD false := by
      intro v mem
      exact preserve v (List.mem_cons_of_mem u mem)
    simp only [List.filterMap_cons, rankedTime_cons]
    cases transformed : transform u with
    | none =>
      obtain ⟨left, right, comp⟩ := ih a b tail
      simp [transformed] at head
      simp only [head.1, head.2, tailRank, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        Option.getD_some, compareTimes_shift]
      rw [shiftTime_eq_zero, shiftTime_eq_zero]
      constructor
      · exact left
      constructor
      · exact right
      rw [comp]
    | some v =>
      simp [transformed] at head
      rw [rankedTime_cons, rankedTime_cons, head.1, head.2]
      cases left : tailRank (p' v) a <;> cases right : tailRank (q' v) b
      · simp
      · rename_i bRest
        obtain ⟨_, zero, _⟩ := ih 0 bRest tail
        simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some,
          compareTimes_shift_right]
        by_cases z : rankedTime q bRest xs = 0
        · simp [z, zero.mp z, shiftTime]
        · have neg := mt zero.mpr z
          simp [z, neg, shiftTime]
      · rename_i aRest
        obtain ⟨zero, _, _⟩ := ih aRest 0 tail
        simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some,
          compareTimes_shift_left]
        by_cases z : rankedTime p aRest xs = 0
        · simp [z, zero.mp z, shiftTime]
        · have neg := mt zero.mpr z
          simp [z, neg, shiftTime]
      · rename_i aRest bRest
        obtain ⟨leftZero, rightZero, comp⟩ := ih aRest bRest tail
        simp only [Option.map_some, Option.getD_some, shiftTime_eq_zero, compareTimes_shift]
        exact ⟨leftZero, rightZero, comp⟩

private theorem historyTime_ranked {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (x : Coordinate k) (history : List (Move k)) (i : Fin r) :
    historyTime profiles x history i =
      let g := profiles.owner i
      let key := lastLocal profiles x g i
      let rank := ((liveKeys profiles x g).filter (fun n => n < key)).card
      if key = 0 then 0 else rankedTime (fun batch => decide (g ∈ batch)) rank history := by
  simp only [historyTime, rankedTime]
  have indices : ((List.range history.length).filter fun n =>
      decide (profiles.owner i ∈ (history[n]?).getD ∅)) =
      ((List.range history.length).filter fun n =>
        ((history[n]?).map (fun batch => decide (profiles.owner i ∈ batch))).getD false) := by
    apply List.filter_congr
    intro n mem
    rw [List.mem_range] at mem
    simp [List.getElem?_eq_getElem mem]
  rw [indices]

private theorem restrict_filterMap {k : ℕ} (g h : Fin k) (moves : List (Move k)) :
    restrictMoves g h moves = moves.filterMap (fun batch =>
      if (retainGroups g h batch).Nonempty then some (retainGroups g h batch) else none) := by
  induction moves with
  | nil => rfl
  | cons batch rest ih =>
    rw [restrict_cons, List.filterMap_cons, ih]
    split <;> rfl

private theorem compareTimes_zero_left {a b : ℕ} (zero : a = 0 ↔ b = 0) :
    compareTimes 0 a = compareTimes 0 b := by
  simp [compareTimes, Nat.pos_iff_ne_zero, zero]

private theorem compareTimes_zero_right {a b : ℕ} (zero : a = 0 ↔ b = 0) :
    compareTimes a 0 = compareTimes b 0 := by
  simp [compareTimes, Nat.pos_iff_ne_zero, zero]

private theorem restricted_history_mode {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (x : Coordinate k) (history : List (Move k)) (i j : Fin r) (g h : Fin k)
    (hi : profiles.owner i = g) (hj : profiles.owner j = h) :
    compareTimes (historyTime profiles x history i) (historyTime profiles x history j) =
      compareTimes (historyTime profiles x (restrictMoves g h history) i)
        (historyTime profiles x (restrictMoves g h history) j) := by
  let first := lastLocal profiles x g i
  let second := lastLocal profiles x h j
  let a := ((liveKeys profiles x g).filter (fun n => n < first)).card
  let b := ((liveKeys profiles x h).filter (fun n => n < second)).card
  let transform := fun batch =>
    if (retainGroups g h batch).Nonempty then some (retainGroups g h batch) else none
  have agree := rankedTime_compaction transform (fun batch => decide (g ∈ batch))
    (fun batch => decide (h ∈ batch)) (fun batch => decide (g ∈ batch))
    (fun batch => decide (h ∈ batch)) a b history (by
      intro batch _
      by_cases nonempty : (retainGroups g h batch).Nonempty
      · simp [transform, nonempty, retain_mem_left, retain_mem_right]
      · have leftAbsent : g ∉ batch := fun mem => nonempty ⟨g, (retain_mem_left g h batch).2 mem⟩
        have rightAbsent : h ∉ batch := fun mem => nonempty ⟨h, (retain_mem_right g h batch).2 mem⟩
        simp [transform, nonempty, leftAbsent, rightAbsent])
  simp only [historyTime_ranked, hi, hj, restrict_filterMap]
  change compareTimes (if first = 0 then 0 else _) (if second = 0 then 0 else _) =
    compareTimes (if first = 0 then 0 else _) (if second = 0 then 0 else _)
  obtain ⟨zeroLeft, zeroRight, mode⟩ := agree
  split <;> split
  · simp
  · exact compareTimes_zero_left zeroRight
  · exact compareTimes_zero_right zeroLeft
  · exact mode

private theorem groupedTail_restrict_history {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (history moves : List (Move k)) (g h : Fin k) :
    groupedTail profiles costs x history moves g h =
      groupedTail profiles costs x (restrictMoves g h history) moves g h := by
  unfold groupedTail
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i owners
    unfold rowTail
    rw [restricted_history_mode profiles x history i j g h owners.1 owners.2]
  · rfl

theorem profile_projection_preserves_cost {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (headPath tailPath : List (Move k))
    (headLegal : validFrom (lengths profiles) (zeroCoordinate k) headPath)
    (headEnd : consume (zeroCoordinate k) headPath = x)
    (tailLegal : validFrom (lengths profiles) x tailPath) (g h : Fin k) :
    let history := liveHistory profiles x headPath
    groupedTail profiles costs x history tailPath g h =
      groupedTail profiles costs x (restrictMoves g h history) (restrictMoves g h tailPath) g h := by
  dsimp only
  rw [fixed_history_projection, groupedTail_restrict_history]

private theorem rankedTime_at {β : Type} (p : β → Bool) (before : List β) (item : β)
    (after : List β) (marked : p item = true) :
    rankedTime p ((before.filter p).length) (before ++ item :: after) = before.length + 1 := by
  induction before with
  | nil => simp [rankedTime_cons, tailRank, marked]
  | cons head rest ih =>
    simp only [List.cons_append, List.length_cons, rankedTime_cons p _ head, List.filter_cons]
    by_cases selected : p head = true <;> simp [selected, tailRank, ih, shiftTime]

private def latestTime {β : Type} (p : β → Bool) : List β → ℕ
  | [] => 0
  | item :: rest =>
    if latestTime p rest = 0 then (if p item then 1 else 0) else latestTime p rest + 1

private theorem latestTime_none {β : Type} (p : β → Bool) (items : List β)
    (absent : ∀ item ∈ items, p item = false) : latestTime p items = 0 := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    have restZero := ih (fun next mem => absent next (List.mem_cons_of_mem _ mem))
    simp [latestTime, restZero, absent item (by simp)]

private theorem latestTime_at {β : Type} (p : β → Bool) (before : List β) (item : β)
    (after : List β) (marked : p item = true) (absent : ∀ next ∈ after, p next = false) :
    latestTime p (before ++ item :: after) = before.length + 1 := by
  induction before with
  | nil => simp [latestTime, latestTime_none p after absent, marked]
  | cons head rest ih => simp [latestTime, ih]

private theorem latestTime_map {β γ : Type} (p : γ → Bool) (f : β → γ) (xs : List β) :
    latestTime p (xs.map f) = latestTime (p ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons item xs ih => simp [latestTime, ih]

private theorem pairMode_latestTime {α : Type} (start : Mode) (cells : List (Option α × Option α)) :
    let left := latestTime (fun c => c.1.isSome) cells
    let right := latestTime (fun c => c.2.isSome) cells
    pairMode start cells = if left = 0 ∧ right = 0 then start else compareTimes left right := by
  induction cells generalizing start with
  | nil => simp [latestTime, pairMode]
  | cons cell rest ih =>
    let left := latestTime (fun c : Option α × Option α => c.1.isSome) rest
    let right := latestTime (fun c : Option α × Option α => c.2.isSome) rest
    change pairMode ((visibleMode cell).getD start) rest = _
    rw [ih]
    change (if left = 0 ∧ right = 0 then (visibleMode cell).getD start
      else compareTimes left right) = _
    rcases cell with ⟨a, b⟩
    cases a <;> cases b <;> by_cases lz : left = 0 <;> by_cases rz : right = 0
    all_goals
      simp only [latestTime, show latestTime (fun c : Option α × Option α => c.1.isSome) rest = left from rfl,
        show latestTime (fun c : Option α × Option α => c.2.isSome) rest = right from rfl]
      simp [compareTimes, visibleMode, lz, rz, Nat.pos_iff_ne_zero]

private theorem lastLocal_spec {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (x : Coordinate k) (g : Fin k) (i : Fin r) :
    (∀ q, q < x g → (letterAt profiles g i q).isSome → q + 1 ≤ lastLocal profiles x g i) ∧
      (0 < lastLocal profiles x g i →
        (letterAt profiles g i (lastLocal profiles x g i - 1)).isSome) := by
  let indices := (List.range (x g)).reverse
  let marked := fun n => (letterAt profiles g i n).isSome
  unfold lastLocal
  change (∀ q, q < x g → marked q →
      q + 1 ≤ ((indices.find? marked).map Nat.succ).getD 0) ∧ _
  cases found : indices.find? marked with
  | none =>
    simp only [Option.map_none, Option.getD_none, Nat.not_lt_zero, false_implies, and_true]
    intro q bound yes
    have mem : q ∈ indices := by simpa [indices] using bound
    exact (List.find?_eq_none.mp found q mem yes).elim
  | some key =>
    obtain ⟨yes, rank, within, which, earlier⟩ := List.find?_eq_some_iff_getElem.mp found
    have rankBound : rank < x g := by simpa [indices] using within
    have keyEq : key = x g - 1 - rank := by
      simpa [indices, List.getElem_reverse] using which.symm
    simp only [Option.map_some, Option.getD_some]
    constructor
    · intro q qBound mark
      by_contra! bigger
      have earlierRank : x g - 1 - q < rank := by omega
      have zero := earlier (x g - 1 - q) earlierRank
      have get : indices[x g - 1 - q]'(earlierRank.trans within) = q := by
        simp [indices, List.getElem_reverse, show x g - 1 - (x g - 1 - q) = q by omega]
      rw [get] at zero
      simp [mark] at zero
    · intro _
      simpa [marked] using yes

private theorem stepKey_bounds {k : ℕ} (z : Coordinate k) (moves : List (Move k))
    (g : Fin k) (step : Coordinate k × Move k) (present : step ∈ placedMoves z moves)
    (moved : g ∈ step.2) : z g < step.1 g ∧ step.1 g ≤ consume z moves g := by
  have mem : step.1 g ∈ stepKeys g (placedMoves z moves) :=
    List.mem_filterMap.mpr ⟨step, present, by simp [moved]⟩
  rw [stepKeys_range, List.mem_range'_1] at mem
  have ge := consume_ge z moves g
  omega

private theorem split_at_key {k : ℕ} (z : Coordinate k) (moves : List (Move k)) (g : Fin k) (key : ℕ)
    (present : key ∈ stepKeys g (placedMoves z moves)) :
    ∃ before move after, moves = before ++ move :: after ∧ g ∈ move ∧
      advance (consume z before) move g = key := by
  induction moves generalizing z with
  | nil => simp [placedMoves, stepKeys] at present
  | cons move moves ih =>
    have disj : (g ∈ move ∧ advance z move g = key) ∨ key ∈ stepKeys g (placedMoves (advance z move) moves) := by
      unfold stepKeys at present ⊢
      by_cases yes : g ∈ move
      · simpa [placedMoves, yes, eq_comm] using present
      · apply Or.inr
        simpa only [placedMoves, List.filterMap_cons, yes, ite_false] using present
    rcases disj with ⟨yes, eq⟩ | later
    · exact ⟨[], move, moves, rfl, yes, eq⟩
    · obtain ⟨before, mid, after, eq, yes, keyEq⟩ := ih _ later
      exact ⟨move :: before, mid, after, congrArg (move :: ·) eq, yes, keyEq⟩

private def stepColumn {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (step : Coordinate k × Move k) : Column α r :=
  fun i => let g := profiles.owner i
           if g ∈ step.2 then letterAt profiles g i (step.1 g - 1) else none

private theorem realize_stepColumns {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (z : Coordinate k) (moves : List (Move k)) :
    realize profiles z moves = (placedMoves z moves).map (stepColumn profiles) := by
  induction moves generalizing z with
  | nil => rfl
  | cons move rest ih =>
    simp only [realize, placedMoves, List.map_cons, ih]
    congr 1
    funext i
    by_cases yes : profiles.owner i ∈ move <;> simp [fixedColumn, stepColumn, advance, yes]

private theorem marked_count {k : ℕ} (keys : Fin k → Finset ℕ) (steps : List (Coordinate k × Move k))
    (g : Fin k) :
    (steps.filter (fun step => decide (g ∈ liveBatch keys step))).length =
      ((stepKeys g steps).filter (fun n => decide (n ∈ keys g))).length := by
  rw [← compressed_count]
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    unfold compressSteps
    rw [List.filterMap_cons]
    unfold occurrences
    by_cases kept : (liveBatch keys step).Nonempty
    · simp only [kept, ite_true, List.filter_cons]
      unfold occurrences compressSteps at ih
      cases hp : decide (g ∈ liveBatch keys step) <;> simp [hp, ih]
    · have absent : g ∉ liveBatch keys step := fun yes => kept ⟨g, yes⟩
      unfold occurrences compressSteps at ih
      simp [absent, kept, ih]

private theorem latestTime_liveRank {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (moves : List (Move k)) (i : Fin r) :
    let x := consume (zeroCoordinate k) moves
    let g := profiles.owner i
    let key := lastLocal profiles x g i
    let rank := ((liveKeys profiles x g).filter (fun n => n < key)).card
    let steps := placedMoves (zeroCoordinate k) moves
    latestTime (fun step => (stepColumn profiles step i).isSome) steps =
      if key = 0 then 0 else
        rankedTime (fun step => decide (g ∈ liveBatch (liveKeys profiles x) step)) rank steps := by
  let x := consume (zeroCoordinate k) moves
  let g := profiles.owner i
  let key := lastLocal profiles x g i
  let keys := liveKeys profiles x
  let rank := ((keys g).filter (fun n => n < key)).card
  let steps := placedMoves (zeroCoordinate k) moves
  let letter := fun step => (stepColumn profiles step i).isSome
  let live := fun step => decide (g ∈ liveBatch keys step)
  change latestTime letter steps = if key = 0 then 0 else rankedTime live rank steps
  obtain ⟨maximum, marked⟩ := lastLocal_spec profiles x g i
  have boundStep {z : Coordinate k} {path : List (Move k)} {step : Coordinate k × Move k}
      (part : step ∈ placedMoves z path) (move : g ∈ step.2) :=
    stepKey_bounds z path g step part move
  have letterWithin (step : Coordinate k × Move k) (move : g ∈ step.2)
      (positive : 0 < step.1 g) (within : step.1 g ≤ x g) (yes : letter step = true) :
      step.1 g ≤ key := by
    have yes' : (letterAt profiles g i (step.1 g - 1)).isSome := by simpa [letter, stepColumn, g, move] using yes
    have lower := maximum _ (by omega) yes'
    change step.1 g - 1 + 1 ≤ key at lower
    omega
  by_cases zero : key = 0
  · rw [ite_eq_left zero]
    apply latestTime_none
    intro step belongs
    by_cases move : g ∈ step.2
    · have limits := boundStep belongs move
      exact Bool.eq_false_iff.mpr fun yes => by
        have pos : 0 < step.1 g := limits.1
        have atMost := letterWithin step move pos limits.2 yes
        omega
    · simp [letter, stepColumn, g, move]
  · rw [ite_eq_right zero]
    have keyMem : key ∈ keys g := by
      apply Finset.mem_erase.mpr
      refine ⟨zero, Finset.mem_image.mpr ⟨i, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have keyAtMost : key ≤ x g := (liveKey_bounds profiles x g keyMem).2
    have keyPos : 0 < key := Nat.pos_of_ne_zero zero
    have occurs : key ∈ stepKeys g steps := by
      change key ∈ stepKeys g (placedMoves (zeroCoordinate k) moves)
      rw [stepKeys_range, List.mem_range'_1]
      change 1 ≤ key ∧ key < 1 + (x g - 0)
      omega
    obtain ⟨pre, edge, post, splitMoves, selected, edgeKey⟩ :=
      split_at_key (zeroCoordinate k) moves g key occurs
    let z := consume (zeroCoordinate k) pre
    let next := advance z edge
    let prefixSteps := placedMoves (zeroCoordinate k) pre
    let suffixSteps := placedMoves next post
    have splitSteps : steps = prefixSteps ++ (next, edge) :: suffixSteps := by
      change placedMoves (zeroCoordinate k) moves = _
      rw [splitMoves, placed_append]
      rfl
    have nextKey : next g = key := edgeKey
    have zKey : z g = key - 1 := by
      have changeKey : next g = z g + 1 := by simp [next, advance, selected]
      omega
    have endAt : consume next post = x := by
      change _ = consume (zeroCoordinate k) moves
      rw [splitMoves, consume_append, consume_cons]
    have atLetter : letter (next, edge) = true := by
      simpa [letter, stepColumn, g, selected, nextKey] using marked keyPos
    have atLive : live (next, edge) = true := by
      simp [live, liveBatch, selected, nextKey, keyMem]
    have afterSilent (step : Coordinate k × Move k) (later : step ∈ suffixSteps) :
        letter step = false := by
      by_cases advanceG : g ∈ step.2
      · have limits := boundStep later advanceG
        rw [nextKey, endAt] at limits
        apply Bool.eq_false_iff.mpr
        intro yes
        have assigned := letterWithin step advanceG (by omega) limits.2 yes
        omega
      · simp [letter, stepColumn, g, advanceG]
    have prefixCount : (prefixSteps.filter live).length = rank := by
      change ((placedMoves (zeroCoordinate k) pre).filter live).length = _
      rw [marked_count, stepKeys_range]
      change ((List.range' 1 (z g - 0)).filter (fun n => decide (n ∈ keys g))).length = rank
      rw [Nat.sub_zero, zKey]
      have restrict : ((List.range' 1 (key - 1)).filter (fun n => decide (n ∈ keys g))) =
          ((List.range' 1 (key - 1)).filter (fun n => decide (n ∈ (keys g).filter (fun a => a < key)))) := by
        apply List.filter_congr
        intro n inRange
        simp only [List.mem_range'_1] at inRange
        have beforeKey : n < key := by omega
        simp [Finset.mem_filter, beforeKey]
      rw [restrict]
      have count := filtered_range_card (a := 0) (b := key - 1)
        (s := (keys g).filter (fun a => a < key)) (Nat.zero_le _)
        (fun n hn => by have := (Finset.mem_filter.mp hn).2; omega)
      simp only [Nat.zero_add, Nat.sub_zero] at count
      rw [count]
      congr 1
      ext n
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun mem => (liveKey_bounds profiles x g mem.1).1
    rw [splitSteps, latestTime_at letter prefixSteps (next, edge) suffixSteps atLetter afterSilent,
      ← prefixCount, rankedTime_at live prefixSteps (next, edge) suffixSteps atLive]

private theorem liveHistory_incomingMode {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (headPath : List (Move k)) (i j : Fin r) :
    let x := consume (zeroCoordinate k) headPath
    let history := liveHistory profiles x headPath
    pairMode .flush (cellsOf i j (realize profiles (zeroCoordinate k) headPath)) =
      compareTimes (historyTime profiles x history i) (historyTime profiles x history j) := by
  let x := consume (zeroCoordinate k) headPath
  let steps := placedMoves (zeroCoordinate k) headPath
  let transform := fun step =>
    if (liveBatch (liveKeys profiles x) step).Nonempty then some (liveBatch (liveKeys profiles x) step) else none
  let pi := fun step => decide (profiles.owner i ∈ liveBatch (liveKeys profiles x) step)
  let pj := fun step => decide (profiles.owner j ∈ liveBatch (liveKeys profiles x) step)
  let qi := fun batch : Move k => decide (profiles.owner i ∈ batch)
  let qj := fun batch : Move k => decide (profiles.owner j ∈ batch)
  let keyi := lastLocal profiles x (profiles.owner i) i
  let keyj := lastLocal profiles x (profiles.owner j) j
  let ri := ((liveKeys profiles x (profiles.owner i)).filter (fun n => n < keyi)).card
  let rj := ((liveKeys profiles x (profiles.owner j)).filter (fun n => n < keyj)).card
  have leftRecover := latestTime_liveRank profiles headPath i
  have rightRecover := latestTime_liveRank profiles headPath j
  change latestTime (fun step => (stepColumn profiles step i).isSome) steps =
    (if keyi = 0 then 0 else rankedTime pi ri steps) at leftRecover
  change latestTime (fun step => (stepColumn profiles step j).isSome) steps =
    (if keyj = 0 then 0 else rankedTime pj rj steps) at rightRecover
  have ⟨zeroL, zeroR, kept⟩ := rankedTime_compaction transform pi pj qi qj ri rj steps (by
    intro step _
    by_cases marked : (liveBatch (liveKeys profiles x) step).Nonempty
    · simp [pi, pj, qi, qj, transform, marked]
    · have absent (g : Fin k) : g ∉ liveBatch (liveKeys profiles x) step := fun yes => marked ⟨g, yes⟩
      simp [pi, pj, transform, marked, absent])
  dsimp only
  rw [pairMode_latestTime, realize_stepColumns]
  simp only [cellsOf, List.map_map, latestTime_map, Function.comp_apply]
  change (if (latestTime (fun step => (stepColumn profiles step i).isSome) steps = 0 ∧
      latestTime (fun step => (stepColumn profiles step j).isSome) steps = 0)
    then Mode.flush else
      compareTimes (latestTime (fun step => (stepColumn profiles step i).isSome) steps)
        (latestTime (fun step => (stepColumn profiles step j).isSome) steps)) = _
  have flushEq (a b : ℕ) :
      (if a = 0 ∧ b = 0 then Mode.flush else compareTimes a b) = compareTimes a b := by
    split
    · rename_i both
      simp [both, compareTimes]
    · rfl
  rw [flushEq, leftRecover, rightRecover, historyTime_ranked, historyTime_ranked, liveHistory_compress]
  change compareTimes (if keyi = 0 then 0 else rankedTime pi ri steps)
      (if keyj = 0 then 0 else rankedTime pj rj steps) =
    compareTimes (if keyi = 0 then 0 else rankedTime qi ri (steps.filterMap transform))
      (if keyj = 0 then 0 else rankedTime qj rj (steps.filterMap transform))
  split <;> split
  · rfl
  · exact compareTimes_zero_left zeroR
  · exact compareTimes_zero_right zeroL
  · exact kept

private theorem realize_append {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (z : Coordinate k) (head tail : List (Move k)) :
    realize profiles z (head ++ tail) = realize profiles z head ++ realize profiles (consume z head) tail := by
  induction head generalizing z with
  | nil => rfl
  | cons move rest ih => simp [realize, consume_cons, ih]

private theorem pairScore_append {α : Type} (sub : α → α → ℤ) (b a : ℕ) (mode : Mode)
    (left right : List (Option α × Option α)) :
    pairScore sub b a mode (left ++ right) =
      pairScore sub b a mode left + pairScore sub b a (pairMode mode left) right := by
  induction left generalizing mode with
  | nil => simp [pairScore, pairMode]
  | cons cell rest ih => simp [pairScore, pairMode, ih, add_assoc]

private theorem grouped_prefix_suffix {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (head tail : List (Move k)) (g h : Fin k) :
    let z := zeroCoordinate k
    let x := consume z head
    groupedTail profiles costs z [] (head ++ tail) g h =
      groupedTail profiles costs z [] head g h +
        groupedTail profiles costs x (liveHistory profiles x head) tail g h := by
  unfold groupedTail
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases owners : profiles.owner i = g ∧ profiles.owner j = h
  · simp only [owners, ite_true, rowTail, realize_append, cellsOf, List.map_append,
      pairScore_append, mul_add]
    have empty (i : Fin r) : historyTime profiles (zeroCoordinate k) [] i = 0 := by
      simp [historyTime, List.getElem?_nil]
    simp only [empty, show compareTimes 0 0 = Mode.flush from rfl]
    rw [show (List.map (fun col => (col i, col j)) (realize profiles (zeroCoordinate k) head)) =
      cellsOf i j (realize profiles (zeroCoordinate k) head) from rfl]
    rw [liveHistory_incomingMode profiles head i j]
    simp only [and_self, ite_true]
  · simp [owners]

theorem exact_prefix_suffix_composition {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (headPath tailPath : List (Move k))
    (headLegal : validFrom (lengths profiles) (zeroCoordinate k) headPath)
    (tailLegal : validFrom (lengths profiles) (consume (zeroCoordinate k) headPath) tailPath) :
    let x := consume (zeroCoordinate k) headPath
    totalTail profiles costs (zeroCoordinate k) [] (headPath ++ tailPath) =
      totalTail profiles costs (zeroCoordinate k) [] headPath +
        totalTail profiles costs x (liveHistory profiles x headPath) tailPath := by
  unfold totalTail
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  by_cases gh : g < h
  · simpa only [gh, ite_true] using grouped_prefix_suffix profiles costs headPath tailPath g h
  · simp [gh]

theorem profile_minima_bound_completion {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (history tailPath : List (Move k))
    (lower : Fin k → Fin k → ℤ)
    (minimum : ∀ g h, g < h → IsProfileMinimum profiles costs x history g h (lower g h))
    (tailLegal : validFrom (lengths profiles) x tailPath)
    (complete : consume x tailPath = lengths profiles) :
    overGroups lower ≤ totalTail profiles costs x history tailPath := by
  unfold overGroups totalTail
  apply Finset.sum_le_sum
  intro g _
  apply Finset.sum_le_sum
  intro h _
  split
  · rename_i gh
    rw [fixed_history_projection]
    exact (minimum g h gh).2 ⟨restrictMoves g h tailPath,
      restricted_complete _ _ _ tailLegal complete g h, rfl⟩
  · exact le_rfl

private theorem unsilenced_cons {α : Type} (cell : Option α × Option α) (tail : List (Option α × Option α)) :
    unsilenced (cell :: tail) =
      if (visibleMode cell).isSome then cell :: unsilenced tail else unsilenced tail := by
  unfold unsilenced
  rw [List.filter_cons]

private theorem letters_left {α : Type} (cells : List (Option α × Option α)) :
    (unsilenced cells).filterMap Prod.fst = cells.filterMap Prod.fst := by
  induction cells with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨left, right⟩
    rw [unsilenced_cons]
    cases left <;> cases right <;> simp [visibleMode, ih]

private theorem letters_right {α : Type} (cells : List (Option α × Option α)) :
    (unsilenced cells).filterMap Prod.snd = cells.filterMap Prod.snd := by
  induction cells with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨left, right⟩
    rw [unsilenced_cons]
    cases left <;> cases right <;> simp [visibleMode, ih]

private theorem realized_letters {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (i : Fin r) (x : Coordinate k) (moves : List (Move k))
    (legal : validFrom (lengths profiles) x moves)
    (complete : consume x moves (profiles.owner i) = lengths profiles (profiles.owner i)) :
    (realize profiles x moves).filterMap (fun col => col i) = remainingLetters profiles x i := by
  induction moves generalizing x with
  | nil =>
    have finish : (profiles.columns (profiles.owner i)).length ≤ x (profiles.owner i) := by
      exact le_of_eq complete.symm
    simp [realize, remainingLetters, List.drop_eq_nil_of_le finish]
  | cons move rest ih =>
    let g := profiles.owner i
    unfold realize
    rw [List.filterMap_cons, ih _ legal.2.2 complete]
    by_cases moved : g ∈ move
    · have within : x g < (profiles.columns g).length := legal.2.1 g moved
      have incremented : advance x move g = x g + 1 := by simp [advance, moved]
      change (match fixedColumn profiles x move i with
        | none => remainingLetters profiles (advance x move) i
        | some a => a :: remainingLetters profiles (advance x move) i) = _
      simp only [fixedColumn, show profiles.owner i = g from rfl, if_pos moved, remainingLetters,
        incremented, letterAt, List.getElem?_eq_getElem within]
      conv_rhs => rw [List.drop_eq_getElem_cons within, List.filterMap_cons]
      rfl
    · have unchanged : advance x move g = x g := by simp [advance, moved]
      simp [fixedColumn, show profiles.owner i = g from rfl, moved, remainingLetters, unchanged]

theorem profile_bound_dominates_row_bound {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (history : List (Move k))
    (pairValues : Fin r → Fin r → ℤ) (groupValues : Fin k → Fin k → ℤ)
    (within : ∀ g, x g ≤ lengths profiles g)
    (rowMinimum : ∀ i j, profiles.owner i < profiles.owner j →
      IsRowMinimum profiles costs x history i j (pairValues i j))
    (groupMinimum : ∀ g h, g < h →
      IsProfileMinimum profiles costs x history g h (groupValues g h)) :
    overGroups (sumRowsInPair profiles pairValues) ≤ overGroups groupValues := by
  unfold overGroups
  apply Finset.sum_le_sum
  intro g _
  apply Finset.sum_le_sum
  intro h _
  split
  · rename_i gh
    obtain ⟨moves, hmove, result⟩ := (groupMinimum g h gh).1
    rw [result]
    unfold sumRowsInPair groupedTail
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split
    · rename_i owner
      let cols := cellsOf i j (realize profiles x moves)
      have left : cols.filterMap Prod.fst = remainingLetters profiles x i := by
        simpa [cols, cellsOf, List.filterMap_map] using
          realized_letters profiles i x moves hmove.1 (owner.1.symm ▸ hmove.2.2.1)
      have right : cols.filterMap Prod.snd = remainingLetters profiles x j := by
        simpa [cols, cellsOf, List.filterMap_map] using
          realized_letters profiles j x moves hmove.1 (owner.2.symm ▸ hmove.2.2.2)
      have idem : unsilenced (unsilenced cols) = unsilenced cols := by simp [unsilenced]
      have ord : profiles.owner i < profiles.owner j := by simpa [owner.1, owner.2] using gh
      apply (rowMinimum i j ord).2
      refine ⟨unsilenced cols, idem, (letters_left cols).trans left,
        (letters_right cols).trans right, ?_⟩
      simp only [rowTail]
      exact congrArg (fun value : ℤ => (costs.weight i j : ℤ) * value)
        (projected_cost_ignores_double_gaps _ _ _ _ cols)
    · exact le_rfl
  · exact le_rfl

private theorem grouped_continuation_composition {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (head first rest : List (Move k)) (g h : Fin k) :
    let x := consume (zeroCoordinate k) head
    let y := consume x first
    let history := liveHistory profiles x head
    let nextHistory := liveHistory profiles y (head ++ first)
    groupedTail profiles costs x history (first ++ rest) g h =
      groupedTail profiles costs x history first g h +
        groupedTail profiles costs y nextHistory rest g h := by
  have splitAtHead := grouped_prefix_suffix profiles costs head (first ++ rest) g h
  have splitAtMid := grouped_prefix_suffix profiles costs (head ++ first) rest g h
  have splitFirst := grouped_prefix_suffix profiles costs head first g h
  dsimp only at splitAtHead splitAtMid splitFirst ⊢
  rw [List.append_assoc, consume_append, splitFirst] at splitAtMid
  linarith

theorem conditioned_profile_consistency {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (headPath : List (Move k)) (move : Move k) (x y : Coordinate k)
    (headLegal : validFrom (lengths profiles) (zeroCoordinate k) headPath)
    (headEnd : consume (zeroCoordinate k) headPath = x)
    (edgeLegal : validFrom (lengths profiles) x [move]) (edgeEnd : advance x move = y)
    (current future : Fin k → Fin k → ℤ)
    (currentMinimum : ∀ g h, g < h →
      IsProfileMinimum profiles costs x (liveHistory profiles x headPath) g h (current g h))
    (futureMinimum : ∀ g h, g < h →
      IsProfileMinimum profiles costs y (liveHistory profiles y (headPath ++ [move])) g h
        (future g h)) :
    overGroups current ≤
      totalTail profiles costs x (liveHistory profiles x headPath) [move] + overGroups future := by
  unfold overGroups totalTail
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  apply Finset.sum_le_sum
  intro h _
  by_cases ordered : g < h
  · simp only [ordered, ite_true]
    obtain ⟨suffix, suffixComplete, suffixCost⟩ := (futureMinimum g h ordered).1
    have fullLegal : validFrom (lengths profiles) x (move :: suffix) := by
      obtain ⟨nonempty, within, _⟩ := edgeLegal
      exact ⟨nonempty, within, edgeEnd.symm ▸ suffixComplete.1⟩
    let candidate := restrictMoves g h (move :: suffix)
    obtain ⟨legal, endLeft, endRight⟩ := restricted_legal (lengths profiles) x x g h _ fullLegal rfl rfl
    have complete : pairComplete (lengths profiles) x g h candidate := by
      refine ⟨legal, (restricted_fixed g h (move :: suffix)).symm, ?_, ?_⟩
      · rw [← endLeft, consume_cons, edgeEnd]
        exact suffixComplete.2.2.1
      · rw [← endRight, consume_cons, edgeEnd]
        exact suffixComplete.2.2.2
    have estimate := (currentMinimum g h ordered).2 ⟨candidate, complete, rfl⟩
    have cost := grouped_continuation_composition profiles costs headPath [move] suffix g h
    dsimp only at cost
    rw [headEnd, show consume x [move] = advance x move from rfl, edgeEnd, ← suffixCost] at cost
    exact estimate.trans_eq ((fixed_history_projection profiles costs x _ (move :: suffix) g h).symm.trans cost)
  · simp [ordered]

theorem difference_at_first_visible_column {α : Type} (sub : α → α → ℤ) (b a : ℕ)
    (s t : Mode) (cells : List (Option α × Option α)) :
    pairScore sub b a s cells - pairScore sub b a t cells =
      (b : ℤ) * (continues t (firstMode cells) - continues s (firstMode cells)) := by
  induction cells with
  | nil => simp [pairScore, firstMode, unsilenced, continues]
  | cons cell tail ih =>
    rcases cell with ⟨left, right⟩
    cases left <;> cases right
    · simpa [pairScore, charge, firstMode, unsilenced, visibleMode] using ih
    all_goals
      cases s <;> cases t <;>
        simp [pairScore, charge, firstMode, unsilenced, visibleMode, continues] <;> ring

private theorem advance_within {k : ℕ} (length z : Coordinate k) (move : Move k)
    (within : ∀ g, z g ≤ length g) (legal : ∀ g ∈ move, z g < length g) :
    ∀ g, advance z move g ≤ length g := by
  intro g
  by_cases selected : g ∈ move
  · simpa [advance, selected] using Nat.succ_le_of_lt (legal g selected)
  · simpa [advance, selected] using within g

private theorem nextLocal_spec {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (x : Coordinate k) (g : Fin k) (i : Fin r) (within : x g ≤ lengths profiles g) :
    x g < nextLocal profiles x g i ∧
      ∀ q, x g ≤ q → q < lengths profiles g → q < nextLocal profiles x g i →
        ((letterAt profiles g i q).isSome ↔ nextLocal profiles x g i ≤ q + 1) := by
  let width := lengths profiles g - x g
  let marked := fun n => (letterAt profiles g i (x g + n)).isSome
  change _ ∧ ∀ q, x g ≤ q → q < lengths profiles g → q < _ → _
  unfold nextLocal
  change x g < (((List.range width).find? marked).map _).getD _ ∧ _
  cases found : (List.range width).find? marked with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    refine ⟨by omega, ?_⟩
    intro q fromX beforeEnd _
    have markedFalse := List.find?_eq_none.mp found (q - x g) (List.mem_range.mpr (by
      dsimp [width]
      omega))
    simp only [marked, show x g + (q - x g) = q by omega] at markedFalse
    have beyond : ¬ lengths profiles g + 1 ≤ q + 1 := by omega
    simp only [beyond, iff_false]
    exact markedFalse
  | some n =>
    simp only [Option.map_some, Option.getD_some]
    obtain ⟨yes, atIndex, indexBound, indexVal, earlier⟩ := List.find?_eq_some_iff_getElem.mp found
    rw [List.getElem_range] at indexVal
    subst atIndex
    refine ⟨by omega, ?_⟩
    intro q fromX beforeEnd beforeFirst
    by_cases reaches : x g + n ≤ q
    · have equal : q = x g + n := by omega
      subst q
      simpa [marked] using yes
    · have earlierFalse := earlier (q - x g) (by omega)
      rw [List.getElem_range] at earlierFalse
      simp only [marked, show x g + (q - x g) = q by omega, Bool.not_eq_true'] at earlierFalse
      have after : ¬ x g + n + 1 ≤ q + 1 := by omega
      simp [earlierFalse, after]

private theorem firstMode_deadline {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (x : Coordinate k) (i j : Fin r) (g h : Fin k) (hi : profiles.owner i = g)
    (hj : profiles.owner j = h) (within : ∀ a, x a ≤ lengths profiles a)
    (moves : List (Move k)) (legal : validFrom (lengths profiles) x moves) :
    firstMode (cellsOf i j (realize profiles x moves)) =
      deadlineMode g h (nextLocal profiles x g i) (nextLocal profiles x h j) (placedMoves x moves) := by
  let firstLeft := nextLocal profiles x g i
  let firstRight := nextLocal profiles x h j
  obtain ⟨leftInitial, leftFirst⟩ := nextLocal_spec profiles x g i (within g)
  obtain ⟨rightInitial, rightFirst⟩ := nextLocal_spec profiles x h j (within h)
  change x g < firstLeft at leftInitial
  change x h < firstRight at rightInitial
  change firstMode (cellsOf i j (realize profiles x moves)) =
    deadlineMode g h firstLeft firstRight (placedMoves x moves)
  generalize orig : x = z at within legal leftInitial rightInitial ⊢
  have leLeft : x g ≤ z g := by rw [← orig]
  have leRight : x h ≤ z h := by rw [← orig]
  clear orig
  induction moves generalizing z with
  | nil => rfl
  | cons move rest ih =>
    obtain ⟨_, selected, legal⟩ := legal
    have leftCell : (fixedColumn profiles z move i).isSome ↔ firstLeft ≤ advance z move g := by
      by_cases advances : g ∈ move
      · simpa [fixedColumn, hi, advance, advances] using
          leftFirst (z g) leLeft (selected g advances) leftInitial
      · simp [fixedColumn, hi, advance, advances, not_le_of_gt leftInitial]
    have rightCell : (fixedColumn profiles z move j).isSome ↔ firstRight ≤ advance z move h := by
      by_cases advances : h ∈ move
      · simpa [fixedColumn, hj, advance, advances] using
          rightFirst (z h) leRight (selected h advances) rightInitial
      · simp [fixedColumn, hj, advance, advances, not_le_of_gt rightInitial]
    cases left : fixedColumn profiles z move i <;>
      cases right : fixedColumn profiles z move j
    · have leftNext : advance z move g < firstLeft := by simpa [left] using leftCell.symm.not
      have rightNext : advance z move h < firstRight := by simpa [right] using rightCell.symm.not
      have later := ih (advance z move) (advance_within _ _ _ within selected) legal leftNext rightNext
        (leLeft.trans (by simp [advance])) (leRight.trans (by simp [advance]))
      simpa [firstMode, cellsOf, realize, unsilenced, visibleMode, left, right, deadlineMode,
        placedMoves, List.find?_cons, not_le_of_gt leftNext, not_le_of_gt rightNext] using later
    · have leftNext : ¬ firstLeft ≤ advance z move g := by simpa [left] using leftCell.symm.not
      have rightNext : firstRight ≤ advance z move h := by simpa [right] using rightCell
      simp [firstMode, cellsOf, realize, unsilenced, visibleMode, left, right, deadlineMode,
        placedMoves, List.find?_cons, leftNext, rightNext]
    · have leftNext : firstLeft ≤ advance z move g := by simpa [left] using leftCell
      have rightNext : ¬ firstRight ≤ advance z move h := by simpa [right] using rightCell.symm.not
      simp [firstMode, cellsOf, realize, unsilenced, visibleMode, left, right, deadlineMode,
        placedMoves, List.find?_cons, leftNext, rightNext]
    · have leftNext : firstLeft ≤ advance z move g := by simpa [left] using leftCell
      have rightNext : firstRight ≤ advance z move h := by simpa [right] using rightCell
      simp [firstMode, cellsOf, realize, unsilenced, visibleMode, left, right, deadlineMode,
        placedMoves, List.find?_cons, leftNext, rightNext]

theorem coordinate_grid_difference {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (s t tailPath : List (Move k))
    (within : ∀ g, x g ≤ lengths profiles g)
    (tailLegal : validFrom (lengths profiles) x tailPath) (g h : Fin k) :
    profileDifference profiles costs x s t tailPath g h =
      gridDifference profiles costs x s t tailPath g h := by
  unfold profileDifference groupedTail gridDifference
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i owners
    simp only [owners, if_true, rowTail, ← mul_sub]
    rw [difference_at_first_visible_column, firstMode_deadline profiles x i j g h owners.1 owners.2
      within tailPath tailLegal, mul_assoc]
  · rename_i absent
    simp [absent]

theorem profile_margins_certify_dominance {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (s t tailPath : List (Move k))
    (prefixS prefixT : ℤ) (upper : Fin k → Fin k → ℤ)
    (tailLegal : validFrom (lengths profiles) x tailPath)
    (complete : consume x tailPath = lengths profiles)
    (margin : ∀ g h, g < h → IsProfileMargin profiles costs x s t g h (upper g h))
    (hDominates : prefixS + overGroups upper ≤ prefixT) :
    prefixS + totalTail profiles costs x s tailPath ≤ prefixT + totalTail profiles costs x t tailPath := by
  have difference : totalTail profiles costs x s tailPath - totalTail profiles costs x t tailPath
      ≤ overGroups upper := by
    unfold totalTail overGroups
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro g _
    apply Finset.sum_le_sum
    intro h _
    split
    · rename_i gh
      rw [fixed_history_projection profiles costs x s tailPath g h,
        fixed_history_projection profiles costs x t tailPath g h]
      exact (margin g h gh).2 ⟨restrictMoves g h tailPath,
        restricted_complete _ _ _ tailLegal complete g h, rfl⟩
    · rename_i gh
      simp [gh]
  omega

theorem two_profile_margin_is_exact {α : Type} {r : ℕ} (profiles : Profiles α 2 r)
    (costs : Affine α r) (x : Coordinate 2) (s t : List (Move 2)) (upper : ℤ)
    (margin : IsProfileMargin profiles costs x s t 0 1 upper) :
    IsGreatest { value | ∃ tailPath,
      validFrom (lengths profiles) x tailPath ∧ consume x tailPath = lengths profiles ∧
      value = totalTail profiles costs x s tailPath - totalTail profiles costs x t tailPath } upper := by
  have all (moves : List (Move 2)) : restrictMoves 0 1 moves = moves
      ↔ ∀ move ∈ moves, move.Nonempty := by
    have retain (move : Move 2) : retainGroups 0 1 move = move := by
      ext i
      fin_cases i <;> simp [retainGroups]
    induction moves with
    | nil => simp [restrictMoves]
    | cons move rest ih =>
      rw [restrict_cons, retain]
      by_cases present : move.Nonempty
      · simp [present, ih]
      · simp [present]
        intro e
        have length_le : (restrictMoves 0 1 rest).length ≤ rest.length := by
          simpa [restrictMoves] using
            (List.length_filter_le (fun batch : Move 2 => decide batch.Nonempty)
              (rest.map fun batch => batch.filter (fun t => t = 0 ∨ t = 1)))
        have eq := congrArg List.length e
        simp at eq
        omega
  have nonempty (moves : List (Move 2)) (y : Coordinate 2)
      (ok : validFrom (lengths profiles) y moves) : ∀ move ∈ moves, move.Nonempty := by
    induction moves generalizing y with
    | nil => simp
    | cons move rest ih =>
      intro candidate member
      rcases List.mem_cons.mp member with rfl | member
      · exact ok.1
      · exact ih _ ok.2.2 _ member
  have complete (m : List (Move 2)) :
      pairComplete (lengths profiles) x 0 1 m ↔
        validFrom (lengths profiles) x m ∧ consume x m = lengths profiles := by
    constructor
    · rintro ⟨ok, _, a, b⟩
      refine ⟨ok, funext ?_⟩
      intro i
      fin_cases i <;> assumption
    · rintro ⟨ok, done⟩
      exact ⟨ok, ((all m).2 (nonempty m x ok)).symm, congrFun done 0, congrFun done 1⟩
  simpa [IsProfileMargin, complete, profileDifference, totalTail, Fin.sum_univ_two, and_assoc] using margin

end GroupAffineChallenge
