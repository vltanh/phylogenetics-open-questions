module

public import AnnotatedWSP.Defs

@[expose] public section

namespace AnnotatedWSP

def Step.profileWidth (path : List Step) : ℕ := (path.map Step.profileAdvance).sum

def Step.queryWidth (path : List Step) : ℕ := (path.map Step.queryAdvance).sum

def Mode.step : Mode → Step
  | .query => .query
  | .diagonal => .diagonal

def lastEventFrom (row : Row) : List Step → ℕ → Option PairEvent → Option PairEvent
  | [], _, previous => previous
  | step :: rest, i, previous =>
      lastEventFrom row rest (i + step.profileAdvance) ((rowEvent row i step).orElse fun _ => previous)

theorem profileWidth_append (xs ys : List Step) :
    Step.profileWidth (xs ++ ys) = Step.profileWidth xs + Step.profileWidth ys := by
  simp [Step.profileWidth]

theorem queryWidth_append (xs ys : List Step) :
    Step.queryWidth (xs ++ ys) = Step.queryWidth xs + Step.queryWidth ys := by
  simp [Step.queryWidth]

theorem profileWidth_run (n : ℕ) :
    Step.profileWidth (List.replicate n .profile) = n := by
  simp [Step.profileWidth, Step.profileAdvance]

theorem queryWidth_run (n : ℕ) :
    Step.queryWidth (List.replicate n .profile) = 0 := by
  simp [Step.queryWidth, Step.queryAdvance]

theorem lastEventFrom_append (row : Row) (xs ys : List Step) (i : ℕ) (last : Option PairEvent) :
    lastEventFrom row (xs ++ ys) i last =
      lastEventFrom row ys (i + Step.profileWidth xs) (lastEventFrom row xs i last) := by
  induction xs generalizing i last with
  | nil => simp [lastEventFrom, Step.profileWidth]
  | cons x xs ih =>
    simp only [List.cons_append, lastEventFrom, ih, Step.profileWidth, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem rowScoreFrom_append (row : Row) (xs ys : List Step) (i j : ℕ) (last : Option PairEvent) :
    rowScoreFrom row (xs ++ ys) i j last =
      rowScoreFrom row xs i j last +
      rowScoreFrom row ys (i + Step.profileWidth xs) (j + Step.queryWidth xs) (lastEventFrom row xs i last) := by
  induction xs generalizing i j last with
  | nil => simp [rowScoreFrom, lastEventFrom, Step.profileWidth, Step.queryWidth]
  | cons x xs ih =>
    simp only [List.cons_append, rowScoreFrom, lastEventFrom, ih, Step.profileWidth, Step.queryWidth,
      List.map_cons, List.sum_cons, add_assoc]

private theorem lastOccupied_le (row : Row) (i : ℕ) : row.lastOccupied i ≤ i := by
  induction i with
  | zero => simp [Row.lastOccupied]
  | succ i ih => unfold Row.lastOccupied; split <;> omega

private theorem emptyRun_event (row : Row) (k d : ℕ) (prev : Option PairEvent) :
    lastEventFrom row (List.replicate d .profile) k prev =
      if k < row.lastOccupied (k+d) then some .profile else prev := by
  induction d with
  | zero =>
    simp [lastEventFrom, Nat.not_lt_of_ge (lastOccupied_le row k)]
  | succ d ih =>
    rw [List.replicate_add, lastEventFrom_append, profileWidth_run, ih]
    rw [show k + (d+1) = (k+d)+1 by omega, Row.lastOccupied]
    cases h : row.occupied (k+d+1)
    · simp [lastEventFrom,rowEvent,h]
    · have hlt : k < k+d+1 := by omega
      simp [lastEventFrom,rowEvent,h,hlt]

theorem afterProfileRun_spec (row : Row) (k i : ℕ) (mode : Mode) (hki : k ≤ i) :
    afterProfileRun row k i mode =
      if k < row.lastOccupied i then some .profile else priorQueryEvent row k mode := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hki
  simp only [afterProfileRun, Nat.add_sub_cancel_left]
  clear hki
  induction d with
  | zero =>
    simp [Nat.not_lt_of_ge (lastOccupied_le row k)]
  | succ d ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rw [show k + (d+1) = (k+d)+1 by omega, Row.lastOccupied]
    cases h : row.occupied (k+d+1)
    · simp [h]
    · have hlt : k < k+d+1 := by omega
      simp [h,hlt]

theorem lastEventFrom_run (row : Row) (k i : ℕ) (mode : Mode) (hki : k ≤ i) :
    lastEventFrom row (List.replicate (i-k) .profile) k (priorQueryEvent row k mode) =
      afterProfileRun row k i mode := by
  rw [emptyRun_event, Nat.add_sub_of_le hki, afterProfileRun_spec _ _ _ _ hki]

theorem profile_opens_iff (row : Row) (k i : ℕ) (mode : Mode) (hki : k ≤ i) :
    afterProfileRun row k i mode ≠ some .profile ↔ row.lastOccupied i ≤ k := by
  rw [afterProfileRun_spec _ _ _ _ hki]
  by_cases hh : k < row.lastOccupied i
  · simp [hh, Nat.not_le_of_lt hh]
  · have hge : row.lastOccupied i ≤ k := Nat.le_of_not_gt hh
    rw [ite_eq_right hh]
    simp only [hge, iff_true]
    cases mode with
    | query => simp [priorQueryEvent]
    | diagonal =>
      by_cases hz : k = 0
      · simp [priorQueryEvent, hz]
      · by_cases ho : row.occupied k = true <;> simp [priorQueryEvent, hz, ho]

private theorem occupied_of_last (row : Row) (i : ℕ) :
    row.lastOccupied i = 0 ∨ row.occupied (row.lastOccupied i) = true := by
  induction i with
  | zero => simp [Row.lastOccupied]
  | succ i ih =>
    unfold Row.lastOccupied
    split
    · exact Or.inr (by assumption)
    · exact ih

private theorem occupied_le_last (row : Row) (k i : ℕ) (hki : k ≤ i)
    (hk : k ≠ 0) (ho : row.occupied k = true) : k ≤ row.lastOccupied i := by
  induction i with
  | zero => omega
  | succ i ih =>
    unfold Row.lastOccupied
    split
    · exact hki
    · apply ih
      by_contra! hh
      have he : k = i+1 := by omega
      subst k
      contradiction

theorem query_opens_iff (row : Row) (k i : ℕ) (mode : Mode) (hki : k ≤ i) :
    afterProfileRun row k i mode ≠ some .query ↔
      k < row.lastOccupied i ∨ (k = row.lastOccupied i ∧ mode = .diagonal) := by
  rw [afterProfileRun_spec _ _ _ _ hki]
  by_cases hh : k < row.lastOccupied i
  · simp [hh]
  · rw [ite_eq_right hh]
    simp only [hh, false_or]
    cases mode with
    | query => simp [priorQueryEvent]
    | diagonal =>
      simp only [priorQueryEvent, and_true]
      by_cases hz : k = 0
      · rw [ite_eq_left hz]
        have he : k = row.lastOccupied i := by omega
        simp [he]
      · rw [ite_eq_right hz]
        by_cases ho : row.occupied k = true
        · have he : k = row.lastOccupied i := by
            have := occupied_le_last row k i hki hz ho
            omega
          rw [ite_eq_left ho, he]
          simp
        · have hn : k ≠ row.lastOccupied i := by
            intro he
            rcases occupied_of_last row i with h | h
            · omega
            · exact ho (he ▸ h)
          simp [ho, hn]

private theorem profileIncrement_eq_score (row : Row) (k i j : ℕ)
    (mode : Mode) (hki : k ≤ i) :
    profileIncrement row k i j =
      rowScoreFrom row [.profile] i j (afterProfileRun row k i mode) := by
  by_cases ho : row.occupied (i+1) = true
  · simp only [profileIncrement, rowScoreFrom, rowEvent, ho, ite_true, Step.profileAdvance,
      Step.queryAdvance, columnScore, add_zero]
    have hh := profile_opens_iff row k i mode hki
    split <;> split <;> simp_all
  · simp [profileIncrement, rowScoreFrom, rowEvent, ho, columnScore]

private theorem profile_run_row (row : Row) (k d j : ℕ) (mode : Mode) :
    (∑ a ∈ Finset.range d, profileIncrement row k (k+a) j) =
      rowScoreFrom row (List.replicate d .profile) k j (priorQueryEvent row k mode) := by
  induction d with
  | zero => simp [rowScoreFrom]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, List.replicate_add, rowScoreFrom_append,
      profileWidth_run, queryWidth_run, Nat.add_zero]
    have hki : k ≤ k+d := by omega
    have he := lastEventFrom_run row k (k+d) mode hki
    simp only [Nat.add_sub_cancel_left] at he
    rw [he]
    exact congrArg (_ + ·) (profileIncrement_eq_score row k (k+d) j mode hki)

theorem profile_run_cost {r : ℕ} (rows : Fin r → Row) (k i j : ℕ)
    (mode : Mode) (_hki : k ≤ i) :
    runCost rows k i j =
      ∑ t, rowScoreFrom (rows t) (List.replicate (i - k) .profile) k j
        (priorQueryEvent (rows t) k mode) := by
  unfold runCost
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => profile_run_row (rows t) k (i-k) j mode

private theorem queryIncrement_eq_score (row : Row) (k i j : ℕ)
    (previous next : Mode) (hki : k ≤ i) :
    queryIncrement row k i j previous next =
      rowScoreFrom row [Mode.step next] i j (afterProfileRun row k i previous) := by
  have hh := query_opens_iff row k i previous hki
  cases next with
  | query =>
    simp only [queryIncrement, Mode.step, reduceCtorEq, false_and, ite_false, rowScoreFrom, rowEvent,
      Step.profileAdvance, Step.queryAdvance, columnScore, add_zero]
    split <;> split <;> simp_all
  | diagonal =>
    by_cases ho : row.occupied (i+1) = true
    · simp [queryIncrement, ho, Mode.step, rowScoreFrom, rowEvent,
        Step.profileAdvance, Step.queryAdvance, columnScore]
    · have hcount : row.residueCount (i+1) = row.residueCount i := by
        unfold Row.residueCount
        rw [List.range_succ, List.filter_append]
        simp [ho]
      simp only [queryIncrement, Mode.step, true_and, ho, rowScoreFrom, rowEvent,
        Step.profileAdvance, Step.queryAdvance, columnScore, add_zero, hcount]
      split <;> split <;> simp_all

theorem final_query_step_cost {r : ℕ} (rows : Fin r → Row) (k i j : ℕ)
    (previous next : Mode) (hki : k ≤ i) :
    nextCost rows k i j previous next =
      ∑ t, rowScoreFrom (rows t) [if next = .diagonal then .diagonal else .query] i j
        (afterProfileRun (rows t) k i previous) := by
  unfold nextCost
  refine Finset.sum_congr rfl fun t _ => ?_
  simpa only [show (if next = .diagonal then Step.diagonal else Step.query) = Mode.step next from by
    cases next <;> decide] using queryIncrement_eq_score (rows t) k i j previous next hki

end AnnotatedWSP
