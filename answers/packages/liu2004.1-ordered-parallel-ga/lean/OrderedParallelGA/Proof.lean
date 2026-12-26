module

public import OrderedParallelGA.Model

@[expose] public section

namespace OrderedParallelGA

variable {α σ : Type}

private theorem serial_seen [DecidableEq α] (seen other : List α)
    (hSeen : ∀ x, x ∈ seen ↔ x ∈ other) (quota : ℕ) (tape : List (Option α)) :
    serial seen quota tape = serial other quota tape := by
  induction tape generalizing seen other quota with
  | nil => rfl
  | cons candidate tape ih =>
    by_cases hQ : quota = 0
    · simp [serial, hQ]
    · cases candidate with
      | none => simp [serial, hQ, ih seen other hSeen quota]
      | some child =>
        by_cases h : child ∈ seen
        · simp [serial, hQ, h, (hSeen child).mp h, ih seen other hSeen quota]
        · have h' : child ∉ other := fun hx => h ((hSeen child).mpr hx)
          have hCons : ∀ x, x ∈ child :: seen ↔ x ∈ child :: other := by
            intro x
            simp [hSeen x]
          simp [serial, hQ, h, h', ih _ _ hCons (quota-1)]

private theorem serial_lengths [DecidableEq α] (seen : List α) (quota : ℕ)
    (tape : List (Option α)) :
    let here := serial seen quota tape
    here.children.length ≤ quota ∧ here.consumed ≤ tape.length ∧
      (here.children.length < quota → here.consumed = tape.length) := by
  induction tape generalizing seen quota with
  | nil => simp [serial]
  | cons candidate tape ih =>
    cases quota with
    | zero => simp [serial]
    | succ quota =>
      cases candidate with
      | none =>
        simpa [serial] using ih seen (quota+1)
      | some child =>
        by_cases h : child ∈ seen
        · simpa [serial, h] using ih seen (quota+1)
        · simpa [serial, h] using ih (child :: seen) quota

private theorem serial_append [DecidableEq α] (seen : List α) (quota : ℕ)
    (tape tail : List (Option α)) :
    let here := serial seen quota tape
    let there := serial (seen ++ here.children) (quota-here.children.length) tail
    serial seen quota (tape ++ tail) =
      ⟨here.children ++ there.children, here.consumed + there.consumed⟩ := by
  induction tape generalizing seen quota with
  | nil => cases serial seen quota tail <;> simp [serial]
  | cons candidate tape ih =>
    by_cases hQ : quota = 0
    · subst quota
      cases tail <;> simp [serial]
    · cases candidate with
      | none =>
        simp only [List.cons_append, serial, ite_eq_right hQ]
        rw [ih seen quota]
        simp [Nat.add_assoc, Nat.add_comm]
      | some child =>
        by_cases h : child ∈ seen
        · simp only [List.cons_append, serial, ite_eq_right hQ, ite_eq_left h]
          rw [ih seen quota]
          simp [Nat.add_assoc, Nat.add_comm]
        · simp only [List.cons_append, serial, ite_eq_right hQ, ite_eq_right h, List.length_cons]
          rw [ih (child :: seen) (quota-1)]
          let here := serial (child :: seen) (quota-1) tape
          have hCarry : ∀ x, x ∈ (child :: seen) ++ here.children ↔
              x ∈ seen ++ child :: here.children := by
            intro x
            simp [or_left_comm]
          rw [serial_seen _ _ hCarry]
          have hSub : quota-(here.children.length+1) = quota-1-here.children.length := by omega
          rw [hSub]
          simp [here, Nat.add_assoc, Nat.add_comm]

private def shiftHit (hit : ℕ × α) : ℕ × α := (hit.1+1, hit.2)

private theorem first_fresh_cons [DecidableEq α] (elites : List α) (candidate : Option α)
    (tape : List (Option α)) :
    firstFresh elites (candidate :: tape) =
      (freshAt elites (candidate :: tape) 0).toList ++
        (firstFresh (candidate.toList ++ elites) tape).map shiftHit := by
  have hTail (i : ℕ) :
      freshAt elites (candidate :: tape) (i+1) =
        (freshAt (candidate.toList ++ elites) tape i).map shiftHit := by
    cases hElem : tape[i]? with
    | none =>
      cases candidate <;> simp [freshAt, hElem]
    | some x =>
      cases x with
      | none =>
        cases candidate <;> simp [freshAt, hElem]
      | some a =>
        cases candidate with
        | none =>
          by_cases h : a ∈ elites ∨ some a ∈ tape.take i <;> simp [freshAt, hElem, h, shiftHit]
        | some b =>
          have h : (a ∈ elites ∨ a = b ∨ some a ∈ tape.take i) ↔
              (a = b ∨ a ∈ elites ∨ some a ∈ tape.take i) := or_left_comm
          simp only [freshAt, List.getElem?_cons_succ, hElem, List.take_succ_cons,
            List.mem_cons, Option.some.injEq, Option.toList_some, List.cons_append,
            List.nil_append, or_assoc, h]
          by_cases hf : a = b ∨ a ∈ elites ∨ some a ∈ tape.take i <;>
            simp [hf, shiftHit, or_assoc, or_left_comm] at *
  unfold firstFresh
  rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
    List.filterMap_map, List.map_filterMap]
  simp only [Function.comp_def, hTail]
  cases freshAt elites (candidate :: tape) 0 <;> rfl

private def freshRecord (tapeLength quota : ℕ) (hits : List (ℕ × α)) : Commit α :=
  let accepted := hits.take quota
  ⟨accepted.map Prod.snd, if quota = 0 then 0 else
    if accepted.length = quota then (accepted.getLast?.map (fun hit => hit.1+1)).getD 0
    else tapeLength⟩

private theorem freshRecord_shift (tapeLength quota : ℕ) (hits : List (ℕ × α))
    (hQuota : 0 < quota) :
    freshRecord (tapeLength+1) quota (hits.map shiftHit) =
      let recorded := freshRecord tapeLength quota hits
      ⟨recorded.children, recorded.consumed+1⟩ := by
  simp only [freshRecord, ← List.map_take, List.map_map, Function.comp_def, shiftHit,
    List.length_map, ite_eq_right hQuota.ne']
  congr 1
  split
  · rename_i hFull
    have hLast : (hits.take quota).getLast? ≠ none := by
      intro h
      have he : hits.take quota = [] := List.getLast?_eq_none_iff.mp h
      rw [he] at hFull
      simp at hFull
      omega
    cases h : (hits.take quota).getLast? with
    | none => exact (hLast h).elim
    | some x => rw [List.getLast?_map, h]; rfl
  · rfl

private theorem freshRecord_prepend (tapeLength quota : ℕ) (hits : List (ℕ × α)) (child : α) :
    freshRecord (tapeLength+1) (quota+1) ((0, child) :: hits.map shiftHit) =
      let recorded := freshRecord tapeLength quota hits
      ⟨child :: recorded.children, recorded.consumed+1⟩ := by
  cases quota with
  | zero => simp [freshRecord]
  | succ q =>
    let shifted := freshRecord (tapeLength+1) (q+1) (hits.map shiftHit)
    calc
      _ = ⟨child :: shifted.children, shifted.consumed⟩ := by
        unfold shifted
        simp only [freshRecord, List.take_succ_cons, ← List.map_take, List.map_cons,
          List.length_cons, Nat.add_right_cancel_iff, Nat.succ_ne_zero]
        cases h : hits.take (q+1) <;> simp [h]
      _ = _ := by dsimp [shifted]; rw [freshRecord_shift _ _ _ (Nat.succ_pos _)]

private theorem serial_fresh_record [DecidableEq α] (elites : List α) (quota : ℕ)
    (tape : List (Option α)) :
    serial elites quota tape = freshRecord tape.length quota (firstFresh elites tape) := by
  induction tape generalizing elites quota with
  | nil => cases quota <;> simp [serial, firstFresh, freshRecord]
  | cons candidate tape ih =>
    cases quota with
    | zero => simp [serial, freshRecord]
    | succ q =>
      rw [first_fresh_cons]
      cases candidate with
      | none =>
        simp only [freshAt, List.getElem?_cons_zero, Option.toList_none, List.nil_append,
          List.length_cons]
        rw [freshRecord_shift _ _ _ (Nat.succ_pos _)]
        simp [serial, ih elites (q+1)]
      | some child =>
        by_cases h : child ∈ elites
        · have he : ∀ x, x ∈ elites ↔ x ∈ child :: elites := by
            intro x
            simp only [List.mem_cons]
            exact ⟨Or.inr, fun hx => hx.elim (fun hEq => hEq.symm ▸ h) id⟩
          simp only [freshAt, List.getElem?_cons_zero, List.take_zero, List.not_mem_nil,
            or_false, ite_eq_left h, Option.toList_none, Option.toList_some,
            List.cons_append, List.nil_append, List.length_cons]
          rw [freshRecord_shift _ _ _ (Nat.succ_pos _), ← ih (child :: elites) (q+1),
            ← serial_seen _ _ he]
          simp [serial, h]
        · simp only [freshAt, List.getElem?_cons_zero, List.take_zero, List.not_mem_nil,
            or_false, ite_eq_right h, Option.toList_some, List.cons_append, List.nil_append,
            List.length_cons]
          rw [freshRecord_prepend, ← ih (child :: elites) q]
          simp [serial, h]

theorem first_fresh_characterization [DecidableEq α] (elites : List α) (quota : ℕ)
    (tape : List (Option α)) :
    let accepted := (firstFresh elites tape).take quota
    let result := serial elites quota tape
    result.children = accepted.map Prod.snd ∧
      result.consumed = if quota = 0 then 0 else
        if accepted.length = quota then
          ((accepted.getLast?).map (fun hit => hit.1 + 1)).getD 0
        else tape.length := by
  rw [serial_fresh_record]
  exact ⟨rfl, rfl⟩

theorem batch_replay [DecidableEq α] (elites : List α) (quota : ℕ)
    (blocks : List (List (Option α))) :
    (batched elites quota blocks).toCommit = serial elites quota blocks.flatten := by
  induction blocks generalizing elites quota with
  | nil => rfl
  | cons block blocks ih =>
    by_cases hQ : quota = 0
    · subst quota
      simp only [batched, List.flatten_cons]
      cases block ++ blocks.flatten <;> simp [serial]
    · simp only [batched, ite_eq_right hQ, List.flatten_cons]
      rw [serial_append]
      split
      · rename_i hFull
        simp only [hFull, Nat.sub_self]
        cases blocks.flatten <;> simp [serial]
      · simpa only using congrArg
          (fun r : Commit α =>
            (⟨(serial elites quota block).children ++ r.children,
              (serial elites quota block).consumed + r.consumed⟩ : Commit α))
          (ih _ _)

theorem batch_overhead [DecidableEq α] (elites : List α) (quota bound : ℕ)
    (blocks : List (List (Option α)))
    (h : ∀ block ∈ blocks, block.length ≤ bound) :
    let result := batched elites quota blocks
    result.consumed ≤ result.evaluated ∧
      result.evaluated ≤ min blocks.flatten.length (result.consumed + (bound - 1)) := by
  induction blocks generalizing elites quota with
  | nil => simp [batched]
  | cons block blocks ih =>
    by_cases hQ : quota = 0
    · simp [batched, hQ]
    · let here := serial elites quota block
      have hv := serial_lengths elites quota block
      have hLen : block.length ≤ bound := h block (List.mem_cons_self ..)
      have hTail := fun b hb => h b (List.mem_cons_of_mem _ hb)
      simp only [batched, ite_eq_right hQ, List.flatten_cons, List.length_append]
      split
      · rename_i hFull
        have hPos : 0 < here.consumed := by
          cases block with
          | nil => simp [serial] at hFull; exact (hQ hFull.symm).elim
          | cons candidate tape =>
            cases candidate with
            | none => simp [here, serial, hQ]
            | some child =>
              by_cases hSeen : child ∈ elites <;> simp [here, serial, hQ, hSeen]
        change here.consumed ≤ block.length ∧
          block.length ≤ min (block.length+blocks.flatten.length) (here.consumed+(bound-1))
        exact ⟨hv.2.1, le_min (by omega) (by omega)⟩
      · rename_i hPartial
        have hShort : here.children.length < quota := lt_of_le_of_ne hv.1 hPartial
        have hConsumed := hv.2.2 hShort
        obtain ⟨hLo, hHi⟩ := ih (elites ++ here.children) (quota-here.children.length) hTail
        let later := batched (elites ++ here.children) (quota-here.children.length) blocks
        change here.consumed+later.consumed ≤ block.length+later.evaluated ∧
          block.length+later.evaluated ≤
            min (block.length+blocks.flatten.length) (here.consumed+later.consumed+(bound-1))
        change later.consumed ≤ later.evaluated at hLo
        change later.evaluated ≤ min blocks.flatten.length (later.consumed+(bound-1)) at hHi
        have hA := (le_min_iff.mp hHi).1
        have hB := (le_min_iff.mp hHi).2
        change here.consumed = block.length at hConsumed
        rw [hConsumed]
        exact ⟨by omega, le_min (by omega) (by omega)⟩

theorem batch_overhead_tight [DecidableEq α] (child : α) (bound : ℕ)
    (positive : 0 < bound) :
    let result := batched [] 1 [some child :: List.replicate (bound - 1) none]
    result.consumed = 1 ∧ result.evaluated = bound := by
  have stop (tape : List (Option α)) : serial [child] 0 tape = ⟨[], 0⟩ := by
    cases tape <;> simp [serial]
  simp [batched, serial, stop]
  omega

theorem trajectory_congr (left right : ℕ → σ → σ) (first steps : ℕ) (state : σ)
    (h : ∀ t s, left t s = right t s) :
    trajectory left first steps state = trajectory right first steps state := by
  have hEq : left = right := funext fun t => funext (h t)
  rw [hEq]

private theorem total_worker_load {p : ℕ} (tasks : List ℕ)
    (assignment : Fin tasks.length → Fin p) :
    (∑ worker, load tasks assignment worker) = tasks.sum := by
  unfold load
  rw [Finset.sum_comm]
  have hTerm (i : Fin tasks.length) :
      (∑ worker, if assignment i = worker then tasks.get i else 0) = tasks.get i := by simp
  simp_rw [hTerm]
  clear hTerm assignment
  induction tasks with
  | nil => simp
  | cons head tail ih =>
    change (∑ i : Fin (tail.length+1), (head :: tail).get i) = (head :: tail).sum
    rw [Fin.sum_univ_succ]
    simpa using congrArg (head + ·) ih

theorem block_worker_load (p : ℕ) (hp : 0 < p) (tasks : List ℕ) (longest : ℕ)
    (h : ∀ work ∈ tasks, work ≤ longest) :
    ∃ assignment : Fin tasks.length → Fin p, ∀ worker,
      p * load tasks assignment worker ≤ tasks.sum + (p-1)*longest := by
  classical
  haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  induction tasks with
  | nil =>
    refine ⟨Fin.elim0, fun w => ?_⟩
    simp [load]
  | cons task tasks ih =>
    obtain ⟨previous, hPrevious⟩ := ih fun work hw => h work (List.mem_cons_of_mem _ hw)
    have hAverage : ∃ w, p*load tasks previous w ≤ tasks.sum := by
      by_contra! hNo
      have hStrict : (∑ _w : Fin p, tasks.sum) < ∑ w : Fin p, p*load tasks previous w :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ => hNo w
      rw [← Finset.mul_sum, total_worker_load] at hStrict
      simpa [nsmul_eq_mul] using hStrict
    obtain ⟨w, hw⟩ := hAverage
    let assignment : Fin (task :: tasks).length → Fin p := Fin.cases w previous
    refine ⟨assignment, fun worker => ?_⟩
    have hLoad : load (task :: tasks) assignment worker =
        (if w = worker then task else 0) + load tasks previous worker := by
      unfold load
      change (∑ i : Fin (tasks.length+1), if Fin.cases w previous i = worker then
        (task :: tasks).get i else 0) =
          (if w = worker then task else 0) + ∑ i, if previous i = worker then tasks.get i else 0
      rw [Fin.sum_univ_succ]
      rfl
    rw [hLoad, Nat.mul_add]
    by_cases hWorker : w = worker
    · subst worker
      have hTask := h task (List.mem_cons_self ..)
      have hMonotone := Nat.mul_le_mul_left (p-1) hTask
      have hp' : p = 1+(p-1) := by omega
      have hSplit : p * task = task+(p-1)*task := by
        conv_lhs => rw [hp']
        ring
      simp only [ite_true, List.sum_cons]
      rw [hSplit]
      omega
    · simp only [ite_eq_right hWorker, mul_zero, zero_add, List.sum_cons]
      exact (hPrevious worker).trans (by omega)

theorem splice_preserves_ungapped_row (a b : List (Option α)) (i j : ℕ)
    (whole : ungap a = ungap b) (cut : ungap (a.take i) = ungap (b.take j)) :
    ungap (a.take i ++ b.drop j) = ungap a := by
  calc
    ungap (a.take i ++ b.drop j) = ungap (a.take i) ++ ungap (b.drop j) := by simp [ungap]
    _ = ungap (b.take j) ++ ungap (b.drop j) := by rw [cut]
    _ = ungap (b.take j ++ b.drop j) := by simp only [ungap, List.filterMap_append]
    _ = ungap a := by rw [List.take_append_drop, whole]

end OrderedParallelGA
