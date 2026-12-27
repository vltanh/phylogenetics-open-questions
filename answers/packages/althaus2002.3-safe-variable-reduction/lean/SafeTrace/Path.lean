module

public import SafeTrace.Defs

@[expose] public section

open scoped BigOperators

namespace SafeTrace

private theorem walk_none (xs : List Label) :
    xs.foldl (fun current label => current.bind (fun node => normalizedStep node label)) none =
      none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem walk_append (start : Node) (xs ys : List Label) :
    labeledWalk start (xs ++ ys) =
      (labeledWalk start xs).bind (fun next => labeledWalk next ys) := by
  unfold labeledWalk
  rw [List.foldl_append]
  generalize xs.foldl (fun current label => current.bind (fun node => normalizedStep node label))
    (some start) = state
  cases state
  · exact walk_none ys
  · rfl

private theorem walk_cons (start : Node) (x : Label) (xs : List Label) :
    labeledWalk start (x :: xs) =
      (normalizedStep start x).bind (fun next => labeledWalk next xs) := by
  simpa [labeledWalk] using walk_append start [x] xs

private theorem walk_nil (start : Node) : labeledWalk start [] = some start := rfl

private def matchKey : Label → Option Index
  | .aligned a b => some (a, b)
  | .leftRun .. | .rightRun .. => none

private theorem gap_keys (start finish : Index) :
    (gapLabels start finish).filterMap matchKey = [] := by
  unfold gapLabels
  split_ifs <;> rfl

private theorem trace_keys (start finish : Index) (pairs : Matches) :
    (traceLabels finish start pairs).filterMap matchKey = pairs := by
  induction pairs generalizing start with
  | nil => exact gap_keys start finish
  | cons p tail ih =>
    rcases p with ⟨i, j⟩
    simp [traceLabels, List.filterMap_append, gap_keys, matchKey, ih]

private theorem step_gap_only {start finish : Node} {labels : List Label}
    (hKeys : ∀ x ∈ labels, matchKey x = none)
    (hWalk : labeledWalk start labels = some finish) :
    start.i ≤ finish.i ∧ start.j ≤ finish.j ∧
      (start.mode ≠ .fresh → start.i = finish.i) ∧
      (start.mode = .afterRight → start.j = finish.j) ∧
      labels = gapLabels (start.i, start.j) (finish.i, finish.j) := by
  induction labels generalizing start with
  | nil =>
    simp only [walk_nil, Option.some.injEq] at hWalk
    subst finish
    simp [gapLabels]
  | cons x xs ih =>
    have hHead := hKeys x List.mem_cons_self
    have hTail : ∀ y ∈ xs, matchKey y = none :=
      fun y hy => hKeys y (List.mem_cons_of_mem _ hy)
    rw [walk_cons] at hWalk
    cases x with
    | aligned i j => simp [matchKey] at hHead
    | leftRun lo hi =>
      have hStep : lo = start.i + 1 ∧ lo ≤ hi ∧ start.mode = .fresh := by
        by_contra h
        simp [normalizedStep, h] at hWalk
      have hAdvance : start.i < hi := by omega
      have hRest : labeledWalk ⟨hi, start.j, .afterLeft⟩ xs = some finish := by
        simpa [normalizedStep, hStep, hAdvance] using hWalk
      obtain ⟨_, hj, hiEq, _, hxs⟩ := ih hTail hRest
      have hiFinish : hi = finish.i := hiEq (show Mode.afterLeft ≠ Mode.fresh by decide)
      have hLt : start.i < finish.i := by omega
      refine ⟨hLt.le, hj, ?_, ?_, ?_⟩
      · simp [hStep.2.2]
      · simp [hStep.2.2]
      · rw [hxs, hiFinish, hStep.1]
        simp [gapLabels, hLt]
    | rightRun lo hi =>
      have hStep : lo = start.j + 1 ∧ lo ≤ hi ∧ start.mode ≠ .afterRight := by
        by_contra h
        simp [normalizedStep, h] at hWalk
      have hAdvance : start.j < hi := by omega
      have hRest : labeledWalk ⟨start.i, hi, .afterRight⟩ xs = some finish := by
        simpa [normalizedStep, hStep, hAdvance] using hWalk
      obtain ⟨_, _, hiEq, hjEq, hxs⟩ := ih hTail hRest
      have hiFinish : start.i = finish.i := hiEq (show Mode.afterRight ≠ Mode.fresh by decide)
      have hjFinish : hi = finish.j := hjEq rfl
      have hLt : start.j < finish.j := by omega
      refine ⟨hiFinish.le, hLt.le, fun _ => hiFinish, fun h => False.elim (hStep.2.2 h), ?_⟩
      rw [hxs, hiFinish, hjFinish, hStep.1]
      simp [gapLabels, hLt]

private theorem gap_walk (start finish : Index)
    (h1 : start.1 ≤ finish.1) (h2 : start.2 ≤ finish.2) :
    pathBetween start finish (gapLabels start finish) := by
  rcases h1.eq_or_lt with ha | ha <;> rcases h2.eq_or_lt with hb | hb
  · refine ⟨.fresh, ?_⟩
    simp [gapLabels, ha, hb, walk_nil]
  · refine ⟨.afterRight, ?_⟩
    simp [gapLabels, ha, hb, walk_cons, walk_nil, normalizedStep, Nat.succ_le_of_lt hb]
  · refine ⟨.afterLeft, ?_⟩
    simp [gapLabels, ha, hb, walk_cons, walk_nil, normalizedStep, Nat.succ_le_of_lt ha]
  · refine ⟨.afterRight, ?_⟩
    simp [gapLabels, ha, hb, walk_cons, walk_nil, normalizedStep,
      Nat.succ_le_of_lt ha, Nat.succ_le_of_lt hb]

private theorem first_match (labels : List Label) :
    (∀ x ∈ labels, matchKey x = none) ∨
      ∃ gap a b tail, labels = gap ++ Label.aligned a b :: tail ∧
        ∀ x ∈ gap, matchKey x = none := by
  induction labels with
  | nil => simp
  | cons y ys ih =>
    cases y with
    | aligned a b => exact Or.inr ⟨[], a, b, ys, rfl, by simp⟩
    | leftRun lo hi =>
      rcases ih with h | ⟨gap, a, b, tail, hEq, hGap⟩
      · exact Or.inl (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · exact h x hx)
      · exact Or.inr ⟨.leftRun lo hi :: gap, a, b, tail, by simp [hEq],
          fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · rfl
            · exact hGap x hx⟩
    | rightRun lo hi =>
      rcases ih with h | ⟨gap, a, b, tail, hEq, hGap⟩
      · exact Or.inl (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · exact h x hx)
      · exact Or.inr ⟨.rightRun lo hi :: gap, a, b, tail, by simp [hEq],
          fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · rfl
            · exact hGap x hx⟩

private theorem read_path (start finish : Index) (labels : List Label)
    (hWalk : pathBetween start finish labels) :
    start.1 ≤ finish.1 ∧ start.2 ≤ finish.2 ∧
      ∃ pairs : Matches, inRectangle start finish pairs ∧
        labels = traceLabels finish start pairs := by
  obtain ⟨mode, hWalk⟩ := hWalk
  rcases first_match labels with hAll | ⟨gap, a, b, tail, hEq, hGap⟩
  · obtain ⟨ha, hb, _, _, hg⟩ := step_gap_only hAll hWalk
    exact ⟨ha, hb, [], by simp [inRectangle], hg⟩
  · rw [hEq, walk_append] at hWalk
    cases hPre : labeledWalk ⟨start.1, start.2, .fresh⟩ gap with
    | none => simp [hPre] at hWalk
    | some mid =>
      have hWalk' : labeledWalk mid (.aligned a b :: tail) = some ⟨finish.1, finish.2, mode⟩ :=
        by simpa [hPre] using hWalk
      rw [walk_cons] at hWalk'
      have hEdge : a = mid.i + 1 ∧ b = mid.j + 1 := by
        by_contra h
        simp [normalizedStep, h] at hWalk'
      have hSuffix : pathBetween (a, b) finish tail :=
        ⟨mode, by simpa [normalizedStep, hEdge] using hWalk'⟩
      have hShort : tail.length < labels.length := by
        rw [hEq, List.length_append, List.length_cons]
        omega
      obtain ⟨ha, hb, pairs, hRect, hLabels⟩ := read_path (a, b) finish tail hSuffix
      obtain ⟨hStartA, hStartB, _, _, hPreLabels⟩ := step_gap_only hGap hPre
      change start.1 ≤ mid.i at hStartA
      change start.2 ≤ mid.j at hStartB
      have hStrictA : start.1 < a := by omega
      have hStrictB : start.2 < b := by omega
      refine ⟨hStrictA.le.trans ha, hStrictB.le.trans hb, (a, b) :: pairs, ?_, ?_⟩
      · refine ⟨?_, List.pairwise_cons.mpr ⟨fun p hp => ?_, hRect.2⟩⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hStrictA, hStrictB, ha, hb⟩
          · obtain ⟨hPa, hPb, hPa', hPb'⟩ := hRect.1 p hp
            exact ⟨hStrictA.trans hPa, hStrictB.trans hPb, hPa', hPb'⟩
        · exact ⟨(hRect.1 p hp).1, (hRect.1 p hp).2.1⟩
      · have hA : a - 1 = mid.i := by omega
        have hB : b - 1 = mid.j := by omega
        simp [hEq, traceLabels, hPreLabels, hLabels, hA, hB, List.append_assoc]
termination_by labels.length

private theorem build_path (start finish : Index) (pairs : Matches)
    (h1 : start.1 ≤ finish.1) (h2 : start.2 ≤ finish.2)
    (hRect : inRectangle start finish pairs) :
    pathBetween start finish (traceLabels finish start pairs) := by
  induction pairs generalizing start with
  | nil => exact gap_walk start finish h1 h2
  | cons p tail ih =>
    rcases p with ⟨a, b⟩
    obtain ⟨hSa, hSb, hFa, hFb⟩ := hRect.1 _ List.mem_cons_self
    have hPair := List.pairwise_cons.mp hRect.2
    have hRectTail : inRectangle (a, b) finish tail := by
      refine ⟨fun q hq => ⟨(hPair.1 q hq).1, (hPair.1 q hq).2, ?_⟩, hPair.2⟩
      exact (hRect.1 q (List.mem_cons_of_mem _ hq)).2.2
    obtain ⟨mode, hWalk⟩ := ih (a, b) hFa hFb hRectTail
    obtain ⟨mid, hGap⟩ := gap_walk start (a - 1, b - 1) (by omega) (by omega)
    have hEq : a = a - 1 + 1 ∧ b = b - 1 + 1 := ⟨by omega, by omega⟩
    refine ⟨mode, ?_⟩
    rw [traceLabels, List.append_assoc, walk_append, hGap]
    change labeledWalk _ (.aligned a b :: _) = _
    rw [walk_cons]
    have hNorm : normalizedStep ⟨a - 1, b - 1, mid⟩ (.aligned a b) = some ⟨a, b, .fresh⟩ :=
      by rw [normalizedStep, ite_eq_left hEq]
    rw [hNorm]
    exact hWalk

/-- Theorem 1, the pair graph's canonical trace representation. -/
theorem canonicalWalk (start finish : Index) (h1 : start.1 ≤ finish.1)
    (h2 : start.2 ≤ finish.2) (labels : List Label) :
    pathBetween start finish labels ↔
      ∃! pairs : Matches, inRectangle start finish pairs ∧
        labels = traceLabels finish start pairs := by
  constructor
  · intro hWalk
    obtain ⟨_, _, pairs, hRect, hLabels⟩ := read_path start finish labels hWalk
    refine ⟨pairs, ⟨hRect, hLabels⟩, ?_⟩
    intro other hOther
    have hEq := congrArg (List.filterMap matchKey) (hOther.2.symm.trans hLabels)
    simpa only [trace_keys] using hEq
  · rintro ⟨pairs, ⟨hRect, hLabels⟩, _⟩
    rw [hLabels]
    exact build_path start finish pairs h1 h2 hRect

/-- Theorem 1, every conditioned arc score is composed of a prefix and suffix. -/
theorem forcedDecomposition (start finish : Index) (forced : Label) (labels : List Label) :
    pathBetween start finish labels ∧ forced ∈ labels ↔
      ∃ pre post : List Label, ∃ u v : Node, ∃ finalMode,
        labels = pre ++ [forced] ++ post ∧
        labeledWalk ⟨start.1, start.2, .fresh⟩ pre = some u ∧
        normalizedStep u forced = some v ∧
        labeledWalk v post = some ⟨finish.1, finish.2, finalMode⟩ := by
  constructor
  · rintro ⟨⟨mode, hWalk⟩, hMem⟩
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hMem
    rw [walk_append] at hWalk
    cases hPrefix : labeledWalk ⟨start.1, start.2, .fresh⟩ pre with
    | none => simp [hPrefix] at hWalk
    | some u =>
      cases hStep : normalizedStep u forced with
      | none => simp [hPrefix, walk_cons, hStep] at hWalk
      | some v =>
        exact ⟨pre, post, u, v, mode, by simp, hPrefix, hStep,
          by simpa [hPrefix, walk_cons, hStep] using hWalk⟩
  · rintro ⟨pre, post, u, v, mode, rfl, hPre, hStep, hPost⟩
    refine ⟨⟨mode, ?_⟩, by simp⟩
    rw [List.append_assoc, walk_append, hPre]
    simpa [walk_cons, hStep] using hPost

end SafeTrace
